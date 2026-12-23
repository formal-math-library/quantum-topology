/-
Tests for boundary-parallel surfaces.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Models.InvarianceOfDomain.Final

/-!
# Tests: boundary-parallel surfaces

Examples: the torus of radius `1 / 2` in the solid torus, the middle level of a thickened
torus, and a surface that meets the boundary, the middle disc of the cylinder `D² × [0,1]`.
Non-examples: the spanning disc of the solid torus, a vertical annulus in a thickened
torus, a torus in the 3-torus, a closed manifold, and the whole boundary plane of the half-space.
Properties: the far end of the product
region, the boundary points of the surface, the isotopy into the boundary, and invariance under
homeomorphisms.  The last test gives the relative form, parallel into a subset `B`, of which the
notion is the case of the boundary.
-/

namespace Manifold3

namespace BoundaryParallelSanity

open unitInterval

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹`. -/
def spanningDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹`. -/
def halfTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- The middle level `T² × {1 / 2}` of the thickened torus `T² × [0,1]`. -/
def middleTorus : Set ((Circle × Circle) × unitInterval) := {p | (p.2 : ℝ) = 1 / 2}

/-- The vertical annulus `{1} × S¹ × [0,1]` of the thickened torus `T² × [0,1]`. -/
def verticalAnnulus : Set ((Circle × Circle) × unitInterval) := {p | p.1.1 = 1}

/-- The torus `T² × {1}` in the 3-torus `T² × S¹`. -/
def torusSlice : Set ((Circle × Circle) × Circle) := {p | p.2 = 1}

/-- The middle disc `D² × {1 / 2}` of the cylinder `D² × [0,1]`. -/
def middleDisc : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval) := {p | (p.2 : ℝ) = 1 / 2}

/-! ### Examples and non-examples -/

/-- In the solid torus `D² × S¹`, the exterior of the unknot, the torus of radius `1 / 2` is
boundary-parallel. -/
theorem solidTorus_halfTorus_isBoundaryParallel : IsBoundaryParallel halfTorus :=
  (isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).mpr
    SolidTorus.isBoundaryParallelRel_torus_half

/-- In the thickened torus `T² × [0,1]`, whose boundary consists of the two ends, the middle
level `T² × {1 / 2}` is boundary-parallel. -/
theorem thickTorus_middleTorus_isBoundaryParallel : IsBoundaryParallel middleTorus := by
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_torus_prod_unitInterval]
  refine isBoundaryParallelRel_slice _ (1 / 2) (by norm_num) (by norm_num) (fun _ => Or.inr rfl) ?_
  rintro x t - (h | h)
  · have h2 := congrArg Subtype.val h
    norm_num at h2
  · have h2 := congrArg Subtype.val h
    norm_num at h2

/-- A surface that meets the boundary: in the cylinder `D² × [0,1]`, a ball whose boundary is the
side `∂D² × [0,1]` with the two ends, the middle disc `D² × {1 / 2}` is boundary-parallel.  It is
pushed up to the top end while its rim, which lies on the boundary, slides along the side. -/
theorem cylinder_middleDisc_isBoundaryParallel : IsBoundaryParallel middleDisc := by
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_closedBall_prod_unitInterval]
  refine isBoundaryParallelRel_slice _ (1 / 2) (by norm_num) (by norm_num)
    (fun _ => Or.inr (Or.inr rfl)) ?_
  rintro x t - (h | h | h)
  · exact Or.inl h
  · have h2 := congrArg Subtype.val h
    norm_num at h2
  · have h2 := congrArg Subtype.val h
    norm_num at h2

/-- The rim of the middle disc lies on the boundary of the cylinder: the disc is properly
embedded, not a surface in the interior. -/
theorem cylinder_middleDisc_inter_boundary :
    middleDisc ∩ TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval) =
      {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.2 : ℝ) = 1 / 2} := by
  rw [TopManifold.boundary_closedBall_prod_unitInterval]
  ext p
  constructor
  · rintro ⟨hp, h | h | h⟩
    · exact ⟨h, hp⟩
    · have hp' : (p.2 : ℝ) = 1 / 2 := hp
      rw [h] at hp'
      norm_num at hp'
    · have hp' : (p.2 : ℝ) = 1 / 2 := hp
      rw [h] at hp'
      norm_num at hp'
  · rintro ⟨h, hp⟩
    exact ⟨hp, Or.inl h⟩

/-- The spanning disc `D² × {1}` of the solid torus is not boundary-parallel: its boundary, the
meridian, does not bound a disc in the boundary torus. -/
theorem solidTorus_spanningDisc_not_isBoundaryParallel : ¬ IsBoundaryParallel spanningDisc :=
  fun h => SolidTorus.not_isBoundaryParallelRel_spanningDisc
    ((isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).mp h)

/-- The vertical annulus `{1} × S¹ × [0,1]` in the thickened torus `T² × [0,1]` is not
boundary-parallel: its two boundary circles lie in different ends. -/
theorem thickTorus_verticalAnnulus_not_isBoundaryParallel : ¬ IsBoundaryParallel verticalAnnulus :=
  fun h => not_isBoundaryParallelRel_of_vertical_segment (fun _ hp => hp) (1, 1) (fun _ => rfl)
    (Or.inl rfl) (Or.inr rfl)
    ((isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_torus_prod_unitInterval).mp h)

/-- In the 3-torus, a closed manifold, the torus `T² × {1}` is not boundary-parallel. -/
theorem threeTorus_torusSlice_not_isBoundaryParallel : ¬ IsBoundaryParallel torusSlice := by
  rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty TopManifold.boundary_torus_prod_circle]
  exact Set.Nonempty.ne_empty ⟨((1, 1), 1), rfl⟩

/-- The boundary plane of the half-space is not boundary-parallel, although it already lies in
the boundary: the plane holds no product region over itself, by invariance of domain. -/
theorem halfSpace_boundary_not_isBoundaryParallel :
    ¬ IsBoundaryParallel (TopManifold.boundary 3 (EuclideanHalfSpace 3)) := by
  rintro ⟨h, hh, -, -, hside⟩
  have hp (u : Fin 3 → ℝ) :
      (⟨!₂[0, u 0, u 1], by simp⟩ : EuclideanHalfSpace 3) ∈
        TopManifold.boundary 3 (EuclideanHalfSpace 3) := by
    rw [TopManifold.boundary_halfSpace]
    rfl
  let clamp : ℝ → I := fun r => Set.projIcc 0 1 zero_le_one (Real.arctan r / 4 + 1 / 2)
  have hclamp : Function.Injective clamp := by
    intro r r' hr
    have hr' := congrArg Subtype.val hr
    have hmem (a : ℝ) : Real.arctan a / 4 + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;>
        linarith [Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a, Real.pi_lt_four]
    rw [show clamp r = _ from Set.projIcc_of_mem _ (hmem r),
      show clamp r' = _ from Set.projIcc_of_mem _ (hmem r')] at hr'
    exact Real.arctan_injective (by linarith [hr'])
  let f : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun u => (h (⟨_, hp u⟩, clamp (u 2))).1
  have hf : Continuous f := by
    refine continuous_subtype_val.comp (hh.continuous.comp (Continuous.prodMk ?_ ?_))
    · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    · exact continuous_projIcc.comp (by fun_prop)
  have hinj : Function.Injective f := by
    intro u v huv
    have huv' := hh.injective (Subtype.ext huv)
    have h12 : !₂[(0 : ℝ), u 0, u 1] = !₂[0, v 0, v 1] :=
      congrArg (fun z => (z.1 : EuclideanHalfSpace 3).1) huv'
    funext i
    fin_cases i
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h12
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h12
    · exact hclamp (congrArg Prod.snd huv')
  have hopen : IsOpen (Set.range f) :=
    (InvarianceOfDomain.isOpenEmbedding_of_injective (by simp) hf hinj).isOpen_range
  have hzero : ∀ y ∈ Set.range f, y 0 = 0 := by
    rintro y ⟨u, rfl⟩
    exact (Set.ext_iff.mp TopManifold.boundary_halfSpace _).mp (hside _ (hp u) _)
  have hline : Continuous fun r : ℝ => f 0 + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    fun_prop
  obtain ⟨r, hr, hr0⟩ := ((((hline.tendsto 0).eventually (hopen.mem_nhds (by simp))).filter_mono
    nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  exact hr0 (by simpa [hzero _ (Set.mem_range_self (0 : Fin 3 → ℝ))] using hzero _ hr)

/-! ### Properties -/

/-- In a space with empty boundary, such as a closed 3-manifold, the only boundary-parallel subset
is the empty one. -/
theorem isBoundaryParallel_iff_eq_empty {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.boundary 3 M = ∅) (S : Set M) : IsBoundaryParallel S ↔ S = ∅ :=
  isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hM

/-- A boundary-parallel subset is homeomorphic to a subset of the boundary. -/
theorem farEnd_homeomorph_subset {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : IsBoundaryParallel S) :
    ∃ T : Set M, T ⊆ TopManifold.boundary 3 M ∧ Nonempty (S ≃ₜ T) :=
  IsBoundaryParallelRel.exists_homeomorph_subset h

/-- Two points of a boundary-parallel subset that lie on the boundary and are joined by a path in
the subset are joined by a path in the boundary. -/
theorem boundary_points_joinedIn {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : IsBoundaryParallel S) {x y : M} (hxy : JoinedIn S x y)
    (hx : x ∈ TopManifold.boundary 3 M) (hy : y ∈ TopManifold.boundary 3 M) :
    JoinedIn (TopManifold.boundary 3 M) x y :=
  IsBoundaryParallelRel.joinedIn h hxy hx hy

/-- A boundary-parallel subset can be isotoped into the boundary: its inclusion moves through
embeddings to an embedding into the boundary, and its points on the boundary stay there. -/
theorem isotopy_into_boundary {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : IsBoundaryParallel S) :
    ∃ H : S × I → M, Continuous H ∧ (∀ t : I, Topology.IsEmbedding fun s : S => H (s, t)) ∧
      (∀ s : S, H (s, 0) = s) ∧ (∀ s : S, H (s, 1) ∈ TopManifold.boundary 3 M) ∧
      ∀ s : S, (s : M) ∈ TopManifold.boundary 3 M → ∀ t : I, H (s, t) ∈ TopManifold.boundary 3 M :=
  IsBoundaryParallelRel.exists_isotopy h

/-- Homeomorphisms preserve and reflect boundary-parallel subsets. -/
theorem image_homeomorph_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (φ : M ≃ₜ N) (S : Set M) : IsBoundaryParallel (φ '' S) ↔ IsBoundaryParallel S :=
  isBoundaryParallel_image_iff φ

/-! ### The relative form -/

/-- A subset is boundary-parallel exactly when it is parallel into the boundary of the ambient
space, however that boundary is described. -/
theorem isBoundaryParallel_iff_rel {M : Type*} [TopologicalSpace M] {B S : Set M}
    (hB : TopManifold.boundary 3 M = B) : IsBoundaryParallel S ↔ IsBoundaryParallelRel B S :=
  isBoundaryParallel_iff_of_boundary_eq hB

end BoundaryParallelSanity

end Manifold3
