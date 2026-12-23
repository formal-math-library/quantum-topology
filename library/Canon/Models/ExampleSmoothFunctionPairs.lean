import Canon.Geometry.Manifold.WithInclusions
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Sets.Opens

universe u

namespace ManifoldSmoothFunctions

open CategoryTheory CategoryTheory.Bicategory TopologicalSpace ManifoldWithInclusions
open scoped Manifold ContDiff

variable {d : ℕ}

/-- An inclusion of `d`-manifolds, seen as a smooth map: a local diffeomorphism is smooth. -/
noncomputable def homSmooth {M N : ManifoldWithInclusions.{u} d} (g : M ⟶ N) :
    C^∞⟮𝓡 d, M; 𝓡 d, N⟯ :=
  ⟨Hom.toFun g, (Hom.isLocalDiffeomorph g).contMDiff⟩

/-- The presheaf of smooth real functions on `Man_d`: `M ↦ C^∞(M, ℝ)`, and an inclusion
`g : M → N` sends a function `s` on `N` to its restriction `s ∘ g` on `M`. -/
noncomputable def smoothFunctions (d : ℕ) : (ManifoldWithInclusions.{u} d)ᵒᵖ ⥤ Type u where
  obj M := C^∞⟮𝓡 d, M.unop; ℝ⟯
  map g := TypeCat.ofHom fun s => s.comp (homSmooth g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The smooth real functions on `d`-manifolds as a pseudofunctor on `Man_d` into categories:
the fibre over `M` is the discrete category on `C^∞(M, ℝ)`. -/
noncomputable def smoothFunctionsPseudofunctor (d : ℕ) :
    LocallyDiscrete (ManifoldWithInclusions.{u} d)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (smoothFunctions.{u} d ⋙ typeToCat.{u}).toPseudofunctor'

/-- An open subset of a `d`-manifold as a `d`-manifold. -/
noncomputable def opensObj (M : ManifoldWithInclusions.{u} d) (V : Opens M) :
    ManifoldWithInclusions.{u} d :=
  ⟨V⟩

/-- The inclusion of an open subset of a `d`-manifold as a partial diffeomorphism, near `v`. -/
noncomputable def opensPartialDiffeo (M : ManifoldWithInclusions.{u} d) (V : Opens M) (v : V) :
    PartialDiffeomorph (𝓡 d) (𝓡 d) V M ∞ where
  toPartialEquiv := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).toPartialEquiv
  open_source := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_source
  open_target := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target
  contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
  contMDiffOn_invFun y hy := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target.mem_nhds hy] with z hz
    exact (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).right_inv hz

/-- The inclusion of an open subset into a `d`-manifold, an inclusion of `Man_d`. -/
noncomputable def opensIncl (M : ManifoldWithInclusions.{u} d) (V : Opens M) :
    opensObj M V ⟶ M where
  toFun := Subtype.val
  isOpenEmbedding := V.isOpen.isOpenEmbedding_subtypeVal
  isLocalDiffeomorph := fun v =>
    ⟨opensPartialDiffeo M V v, by
      simp only [opensPartialDiffeo, Opens.openPartialHomeomorphSubtypeCoe_source]
      exact Set.mem_univ _, fun _ _ => rfl⟩

/-- The unit circle `S¹ ⊆ ℝ²` as a `1`-manifold, with its stereographic atlas. -/
noncomputable abbrev circle : ManifoldWithInclusions.{0} 1 :=
  ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩

/-- The point `(1, 0)` of the circle. -/
noncomputable def pole : circle :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- The circle with the point `(1, 0)` removed, an open arc. -/
def arc : Opens circle :=
  ⟨{x | x ≠ pole}, isOpen_ne⟩

/-- The inclusion of the open arc `S¹ ∖ {(1, 0)}` into the circle. -/
noncomputable def arcIncl : opensObj circle arc ⟶ circle :=
  opensIncl circle arc

/-- The first coordinate `(x, y) ↦ x` on the circle, a smooth real function. -/
noncomputable def firstCoord : C^∞⟮𝓡 1, circle; ℝ⟯ :=
  ⟨fun p => EuclideanSpace.proj (0 : Fin 2) (p : EuclideanSpace ℝ (Fin 2)), by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 1))⟩

/-- The first coordinate takes the value `1` at `(1, 0)` and `-1` at `(-1, 0)`: it is not
constant. -/
theorem firstCoord_pole : firstCoord pole = 1 ∧ firstCoord (-pole) = -1 := by
  refine ⟨?_, ?_⟩ <;> simp [firstCoord, pole]

/-- The point `(-1, 0)`, a point of the open arc `S¹ ∖ {(1, 0)}`. -/
noncomputable def antipode : opensObj circle arc :=
  ⟨-pole, fun h => by
    have h' := congrArg (fun p : circle => firstCoord p) h
    rw [firstCoord_pole.1, firstCoord_pole.2] at h'
    norm_num at h'⟩

/-- The pair `(S¹, x)`: the circle with its first coordinate, an object of the `CoGrothendieck`
category of the smooth real functions on `Man_1`. -/
noncomputable def circleFirstCoord :
    Pseudofunctor.CoGrothendieck (smoothFunctionsPseudofunctor.{0} 1) :=
  ⟨circle, ⟨firstCoord⟩⟩

/-- The pair `(S¹, x)` differs from the pair `(S¹, 0)` over the same circle: the fibre is read. -/
theorem circleFirstCoord_ne_const :
    circleFirstCoord ≠ ⟨circle, ⟨ContMDiffMap.const (0 : ℝ)⟩⟩ := by
  intro h
  have h1 : (Discrete.mk firstCoord : Discrete C^∞⟮𝓡 1, circle; ℝ⟯) =
      Discrete.mk (ContMDiffMap.const 0) :=
    eq_of_heq (congr_arg_heq Pseudofunctor.CoGrothendieck.fiber h)
  have h2 := congrArg (fun s : Discrete C^∞⟮𝓡 1, circle; ℝ⟯ => s.as pole) h1
  change firstCoord pole = (0 : ℝ) at h2
  rw [firstCoord_pole.1] at h2
  exact one_ne_zero h2

/-- Restricting `(S¹, x)` to the open arc `S¹ ∖ {(1, 0)}`: the fibre map of the pseudofunctor along
the arc's inclusion sends `x` to the function on the arc whose value at `(-1, 0)` is `-1`. -/
theorem restrict_firstCoord_arc :
    DFunLike.coe (F := C^∞⟮𝓡 1, opensObj circle arc; ℝ⟯)
      (((smoothFunctionsPseudofunctor.{0} 1).map arcIncl.op.toLoc).toFunctor.obj
        ⟨firstCoord⟩).as antipode = -1 :=
  firstCoord_pole.2

/-- The open arc `S¹ ∖ {(1, 0)}` with the restriction of the first coordinate: the pair
`(S¹ ∖ {(1, 0)}, x|)`. -/
noncomputable def arcFirstCoord :
    Pseudofunctor.CoGrothendieck (smoothFunctionsPseudofunctor.{0} 1) :=
  ⟨opensObj circle arc,
    ((smoothFunctionsPseudofunctor.{0} 1).map arcIncl.op.toLoc).toFunctor.obj ⟨firstCoord⟩⟩

/-- The inclusion of the arc, with the identity of fibres, is a morphism of pairs
`(S¹ ∖ {(1, 0)}, x|) ⟶ (S¹, x)`: the function on the arc is the restriction of `x`. -/
noncomputable def arcFirstCoordHom : arcFirstCoord ⟶ circleFirstCoord :=
  ⟨arcIncl, 𝟙 _⟩

/-- The morphism of pairs lies over the arc's inclusion, which misses `(1, 0)`: it is no
isomorphism of the base. -/
theorem arcFirstCoordHom_base :
    arcFirstCoordHom.base = arcIncl ∧ pole ∉ Set.range (Hom.toFun arcIncl) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨y, hy⟩
  exact y.2 hy

end ManifoldSmoothFunctions
