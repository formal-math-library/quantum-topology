/-
The annulus `S¹ × [0, 1] × {1/2}` of the thickened annulus `S¹ × [0, 1] × [0, 1]`.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Topology.BicollarSlice
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.BoundaryArcs
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.Irreducible

/-!
# An incompressible annulus that is not boundary-incompressible

The thickened annulus `(Circle × [0, 1]) × [0, 1]` is a solid torus whose boundary is the set of
points with one of the two interval coordinates equal to `0` or to `1`.  Its middle level
`Circle × [0, 1] × {1/2}` is a properly embedded, two-sided annulus.  It is a retract, hence
incompressible, but the arc `{1} × [0, 1] × {1/2}` across it can be pushed over the top of the
solid torus into the boundary, although its end points lie on different boundary circles of the
annulus: the annulus is not boundary-incompressible.

## Main statements

In the namespace `Manifold3.CompressibleAnnulus`:

* `isCompact`, `isConnected`, `isProperSubmanifold`, `isBicollared`: the middle level is a compact
  connected properly embedded bicollared surface.
* `not_boundsBall`: it is not a sphere bounding a ball.
* `isLoopContractible`, `isIncompressible`: it satisfies the loop condition, being a retract,
  and it is incompressible, an annulus being neither a sphere, nor a projective plane, nor a
  disc.
* `midArc`, `injective_midArc`, `exists_homotopic_map_midArc`, `not_forall_mem_ends`: the arc
  across the middle level is injective and can be pushed over the top, but no path of the two
  ends of the middle level joins its end points.
* `not_isBoundaryIncompressibleRel_midLevel`, `not_isBoundaryIncompressibleRel`: the middle level
  is not boundary-incompressible relative to the set of points with an interval coordinate equal
  to `0` or `1`, and the same holds with any nonempty space in place of the circle.
* `isTwoSided`, `not_isBoundaryIncompressible`: that set is the boundary of the thickened annulus
  (`TopManifold.boundary_annulus_prod_unitInterval`), so the middle level is two-sided, and it is
  not boundary-incompressible, the arc across it being embedded.
* `boundary_annulus`, `boundary_annulus_eq_preimage`: the boundary of the middle level, as a
  surface, consists of its two boundary circles, which are its part on the boundary of the
  thickened annulus.
-/

open Topology unitInterval Set Metric

namespace Manifold3

namespace CompressibleAnnulus

/-! ### The middle level as a surface -/

/-- The closed annulus `S¹ × [0, 1]` has a chart into the closed half-plane at each of its
points. -/
theorem exists_chart_circle_prod_unitInterval (y : Circle × I) :
    ∃ ψ : OpenPartialHomeomorph (Circle × I) (EuclideanHalfSpace 2), y ∈ ψ.source :=
  ⟨(chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) y).trans
    (Manifold.euclideanProdHalfSpace ((Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv)
      rfl).toOpenPartialHomeomorph, by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source _ y, mem_univ _⟩⟩

/-- The middle level of the thickened annulus is compact. -/
theorem isCompact : IsCompact {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  (isClosed_eq continuous_snd continuous_const).isCompact

/-- The middle level of the thickened annulus is connected. -/
theorem isConnected : IsConnected {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  isConnected_iff_connectedSpace.2
    ((Topology.sliceUnitIntervalHomeomorph (Circle × I)).symm.surjective.connectedSpace
      (Topology.sliceUnitIntervalHomeomorph (Circle × I)).symm.continuous)

/-- The middle level of the thickened annulus is a proper `2`-dimensional submanifold, with
submanifold charts of type (β) along its two boundary circles. -/
theorem isProperSubmanifold :
    TopManifold.IsProperSubmanifold 3 2 {p : (Circle × I) × I | p.2 = Topology.midLevel} := by
  have h : {p : (Circle × I) × I | p.2 = Topology.midLevel} = univ ×ˢ {Topology.midLevel} := by
    ext p
    simp
  rw [h]
  exact TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
    exists_chart_circle_prod_unitInterval BoundaryParallelDisc.exists_chart_midLevel

/-- The middle level of the thickened annulus is bicollared. -/
theorem isBicollared :
    Topology.IsBicollared
      (Subtype.val : {p : (Circle × I) × I | p.2 = Topology.midLevel} → (Circle × I) × I) :=
  Topology.isBicollared_slice_unitInterval (Circle × I)

/-- The middle level of the thickened annulus bounds no ball: it is not homeomorphic to the
2-sphere. -/
theorem not_boundsBall : ¬ BoundsBall {p : (Circle × I) × I | p.2 = Topology.midLevel} := by
  rintro ⟨f, hf, -, himg⟩
  let e₁ : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ
      {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
    (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]; exact himg))
  let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} :=
    { toFun := fun y => ⟨⟨y, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩
      invFun := fun x => ⟨x.1.1, mem_sphere_zero_iff_norm.2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (Circle.isEmpty_homeomorph_prod_sphere I).false
    ((Homeomorph.prodComm I Circle).trans
      ((Topology.sliceUnitIntervalHomeomorph (Circle × I)).symm.trans (e₁.symm.trans e₂.symm)))

/-- The boundary loop of every compressing disc of the middle level of the thickened annulus is
null-homotopic in it: it is a retract. -/
theorem isLoopContractible :
    IsLoopContractible {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  LevelTorus.isLoopContractible_level Topology.midLevel

/-- The middle level of the thickened annulus satisfies the loop condition: the boundary circle
of a compressing disc is null-homotopic in the annulus, so it bounds a disc there. -/
theorem isLoopIncompressible :
    IsLoopIncompressible {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  isLoopContractible.isLoopIncompressible_of_annulus
    ⟨(Topology.sliceUnitIntervalHomeomorph (Circle × I)).trans (Homeomorph.prodComm Circle I)⟩

/-- The thickened annulus `(S¹ × [0, 1]) × [0, 1]` is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 ((Circle × I) × I) :=
  (TopManifold.isTopologicalManifold_circle.prod_one
    TopManifold.isTopologicalManifold_unitInterval).prod_one
    TopManifold.isTopologicalManifold_unitInterval

/-- The middle level of the thickened annulus is incompressible: it is a properly embedded
surface of a 3-manifold, it satisfies the loop condition and, being an annulus, it is neither a
sphere, nor a projective plane, nor a disc. -/
theorem isIncompressible : IsIncompressible {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  isLoopIncompressible.isIncompressible_of_prod_circle
    (IsSurfaceIn.of_isProperSubmanifold isTopologicalManifold isProperSubmanifold)
    ((Topology.sliceUnitIntervalHomeomorph (Circle × I)).trans (Homeomorph.prodComm Circle I))

/-! ### The arc across the annulus -/

/-- The straight path `t ↦ (t, 1/2)` across the middle of the unit square. -/
noncomputable def across : Path ((0 : I), Topology.midLevel) ((1 : I), Topology.midLevel) where
  toFun t := (t, Topology.midLevel)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The path of the unit square from `(0, 1/2)` to `(1, 1/2)` that runs up the left side, along
the top side and down the right side. -/
noncomputable def overTop : Path ((0 : I), Topology.midLevel) ((1 : I), Topology.midLevel) where
  toFun t := (projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1),
    projIcc (0 : ℝ) 1 zero_le_one (min (1 / 2 + 3 / 2 * (t : ℝ)) (2 - 3 / 2 * (t : ℝ))))
  continuous_toFun := by
    refine Continuous.prodMk (continuous_projIcc.comp (by fun_prop))
      (continuous_projIcc.comp (by fun_prop))
  source' := by
    refine Prod.ext (projIcc_of_le_left zero_le_one (by norm_num)) (Subtype.ext ?_)
    simp [projIcc, Topology.midLevel]
    norm_num
  target' := by
    refine Prod.ext (projIcc_of_right_le zero_le_one (by norm_num)) (Subtype.ext ?_)
    simp [projIcc, Topology.midLevel]
    norm_num

/-- The path `overTop` stays on the left, top and right sides of the unit square. -/
theorem overTop_mem (t : I) : (overTop t).1 = 0 ∨ (overTop t).1 = 1 ∨ (overTop t).2 = 1 := by
  rcases le_or_gt (t : ℝ) (1 / 3) with h | h
  · exact Or.inl (projIcc_of_le_left zero_le_one (by linarith))
  rcases le_or_gt (2 / 3) (t : ℝ) with h' | h'
  · exact Or.inr (Or.inl (projIcc_of_right_le zero_le_one (by linarith)))
  · refine Or.inr (Or.inr (projIcc_of_right_le zero_le_one ?_))
    rw [le_min_iff]
    constructor <;> linarith

/-- In the unit square the straight path across the middle is homotopic, with fixed end points, to
the path over the top. -/
theorem homotopic_across_overTop : across.Homotopic overTop := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

/-- The arc `{x₀} × [0, 1] × {1/2}` across the middle level of `X × [0, 1] × [0, 1]`. -/
noncomputable def midArc {X : Type*} [TopologicalSpace X] (x₀ : X) :
    Path (⟨((x₀, 0), Topology.midLevel), rfl⟩ : {p : (X × I) × I | p.2 = Topology.midLevel})
      ⟨((x₀, 1), Topology.midLevel), rfl⟩ where
  toFun t := ⟨((x₀, t), Topology.midLevel), rfl⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := rfl
  target' := rfl

/-- The arc across the middle level is injective. -/
theorem injective_midArc {X : Type*} [TopologicalSpace X] (x₀ : X) :
    Function.Injective (midArc x₀) := fun _ _ h =>
  congrArg (fun q : {p : (X × I) × I | p.2 = Topology.midLevel} => (q : (X × I) × I).1.2) h

/-- The arc across the middle level is homotopic in `X × [0, 1] × [0, 1]`, with fixed end points,
to a path over the top, which stays in the set of points with an interval coordinate equal to `0`
or `1`. -/
theorem exists_homotopic_map_midArc {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ∃ β : Path (((x₀, 0), Topology.midLevel) : (X × I) × I) ((x₀, 1), Topology.midLevel),
      range β ⊆ {p : (X × I) × I | p.1.2 = 0 ∨ p.1.2 = 1 ∨ p.2 = 0 ∨ p.2 = 1} ∧
      ((midArc x₀).map continuous_subtype_val).Homotopic β := by
  let j : C(I × I, (X × I) × I) := ⟨fun q => ((x₀, q.1), q.2), by fun_prop⟩
  refine ⟨overTop.map j.continuous, ?_, homotopic_across_overTop.map j⟩
  rintro _ ⟨t, rfl⟩
  rcases overTop_mem t with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr h2))

/-- No path of the middle level from `(x₀, 0, 1/2)` to `(x₀, 1, 1/2)` stays in its two ends
`X × {0, 1} × {1/2}`. -/
theorem not_forall_mem_ends {X : Type*} [TopologicalSpace X] {x₀ : X}
    (β' : Path (⟨((x₀, 0), Topology.midLevel), rfl⟩ :
      {p : (X × I) × I | p.2 = Topology.midLevel}) ⟨((x₀, 1), Topology.midLevel), rfl⟩) :
    ¬ ∀ t, (β' t : (X × I) × I).1.2 = 0 ∨ (β' t : (X × I) × I).1.2 = 1 := by
  intro hβ'
  have hf : Continuous fun p : {p : (X × I) × I | p.2 = Topology.midLevel} =>
      ((p : (X × I) × I).1.2 : ℝ) := by fun_prop
  obtain ⟨t, ht⟩ := β'.exists_apply_eq_of_lt_of_lt hf (c := 1 / 2) (by norm_num) (by norm_num)
  rcases hβ' t with h0 | h1
  · rw [h0] at ht
    norm_num at ht
  · rw [h1] at ht
    norm_num at ht

/-- For a nonempty space `X`, the middle level `X × [0, 1] × {1/2}` of `X × [0, 1] × [0, 1]` is not
boundary-incompressible with respect to the set of points with an interval coordinate equal to
`0` or `1`: an arc `{x} × [0, 1] × {1/2}` can be pushed over the top into that set, but its end
points cannot be joined inside the two ends `X × {0, 1} × {1/2}` of the middle level. -/
theorem not_isBoundaryIncompressibleRel_midLevel (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ IsBoundaryIncompressibleRel {p : (X × I) × I | p.1.2 = 0 ∨ p.1.2 = 1 ∨ p.2 = 0 ∨ p.2 = 1}
      {p : (X × I) × I | p.2 = Topology.midLevel} := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨β', hβ', -⟩ := h _ _ (midArc x₀) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (exists_homotopic_map_midArc x₀)
  refine not_forall_mem_ends β' fun t => ?_
  have hmid : (β' t : (X × I) × I).2 = Topology.midLevel := (β' t).2
  rcases hβ' t with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · exact Or.inr h1
  · exact absurd (hmid.symm.trans h2) BoundaryParallelDisc.midLevel_ne_zero
  · exact absurd (hmid.symm.trans h3) BoundaryParallelDisc.midLevel_ne_one

/-- The middle level of the thickened annulus is not boundary-incompressible. -/
theorem not_isBoundaryIncompressibleRel :
    ¬ IsBoundaryIncompressibleRel
      {p : (Circle × I) × I | p.1.2 = 0 ∨ p.1.2 = 1 ∨ p.2 = 0 ∨ p.2 = 1}
      {p : (Circle × I) × I | p.2 = Topology.midLevel} :=
  not_isBoundaryIncompressibleRel_midLevel Circle

/-! ### The intrinsic boundary -/

/-- The middle level of the thickened annulus is two-sided: its bicollar neighbourhood
`S¹ × [0, 1] × [1/4, 3/4]` meets the boundary of the thickened annulus exactly over the two
boundary circles of the annulus. -/
theorem isTwoSided : IsTwoSided {p : (Circle × I) × I | p.2 = Topology.midLevel} := by
  refine IsTwoSidedRel.isTwoSided ?_
    (isTwoSidedRel_slice_unitInterval (Circle × I) {x : Circle × I | x.2 = 0 ∨ x.2 = 1})
  rw [TopManifold.boundary_annulus_prod_unitInterval]
  ext p
  exact or_assoc.symm

/-- The boundary of the middle level of the thickened annulus, as a surface, consists of its two
boundary circles. -/
theorem boundary_annulus :
    TopManifold.boundary 2 ↥{p : (Circle × I) × I | p.2 = Topology.midLevel} =
      {x : {p : (Circle × I) × I | p.2 = Topology.midLevel} |
        (x : (Circle × I) × I).1.2 = 0 ∨ (x : (Circle × I) × I).1.2 = 1} := by
  rw [← TopManifold.preimage_boundary (Topology.sliceUnitIntervalHomeomorph (Circle × I)),
    TopManifold.boundary_circle_prod_unitInterval]
  rfl

/-- The boundary of the middle level of the thickened annulus is its part on the boundary of the
thickened annulus. -/
theorem boundary_annulus_eq_preimage :
    TopManifold.boundary 2 ↥{p : (Circle × I) × I | p.2 = Topology.midLevel} =
      Subtype.val ⁻¹' TopManifold.boundary 3 ((Circle × I) × I) := by
  rw [boundary_annulus, TopManifold.boundary_annulus_prod_unitInterval]
  ext x
  have hx : (x : (Circle × I) × I).2 = Topology.midLevel := x.2
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hx.symm.trans h) BoundaryParallelDisc.midLevel_ne_zero
    · exact absurd (hx.symm.trans h) BoundaryParallelDisc.midLevel_ne_one

/-- The middle level of the thickened annulus is not boundary-incompressible: the arc
`{1} × [0, 1] × {1/2}` across it is embedded and can be pushed over the top into the boundary of
the thickened annulus, but its end points lie on different boundary circles of the annulus. -/
theorem not_isBoundaryIncompressible :
    ¬ IsBoundaryIncompressible {p : (Circle × I) × I | p.2 = Topology.midLevel} := by
  intro h
  obtain ⟨β, hβ, hαβ⟩ := exists_homotopic_map_midArc (1 : Circle)
  obtain ⟨β', hβ', -⟩ := h.exists_homotopic_of_injective (midArc 1) (injective_midArc 1)
    (by rw [boundary_annulus]; exact Or.inl rfl) (by rw [boundary_annulus]; exact Or.inr rfl)
    ⟨β, by rwa [TopManifold.boundary_annulus_prod_unitInterval], hαβ⟩
  refine not_forall_mem_ends β' fun t => ?_
  have ht := hβ' t
  rw [boundary_annulus] at ht
  exact ht

end CompressibleAnnulus

end Manifold3
