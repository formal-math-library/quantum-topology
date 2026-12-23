/-
Torus bundles over the line and over the circle, as 3-manifolds over the half-space.
-/
import Canon.Manifold3.Models.StandardSurfaces
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Torus bundles

Two 3-manifolds built from the torus `S¹ × S¹` and the line, in the block of 3-manifolds charted
over the half-space of dimension three (`𝓡∂ 3`), next to those of
`Canon.Manifold3.Models.Standard`.

* `Manifold3.TorusLine`: the product `S¹ × S¹ × ℝ`.  It is orientable, irreducible and without
  boundary, and it is **not compact**.  Its torus `S¹ × S¹ × {0}` (`Manifold3.TorusLine.slice`)
  is a compact, connected, two-sided, properly embedded, incompressible surface which bounds no
  ball.
* `Manifold3.ReflectionTorusBundle`: the torus bundle over the circle whose monodromy is the
  reflection `(a, b) ↦ (a, b⁻¹)` of the torus, the quotient of `S¹ × S¹ × ℝ` by
  `(a, b, t) ∼ (a, b⁻¹, t + 1)`.  It is compact, irreducible and without boundary, and it is
  **not orientable**, because the reflection reverses the orientation of the torus.  Its fibre
  (`Manifold3.ReflectionTorusBundle.fibre`) is a compact, connected, two-sided, properly
  embedded, incompressible torus which bounds no ball.

Both are charted over the half-space through `Manifold.HalfSpaceProdRealOverHalfSpace`, the
passage from the model `[0, ∞) × ℝ^(k-1) × ℝ` of a product with the line, or of a mapping torus,
to the half-space of dimension `k + 1`.

Irreducibility rests on Alexander's theorem through `Canon.Lemmas.Manifold3.MappingTorusFibre`:
a sphere in either manifold lifts to the universal cover `ℝ³`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

/-! ### From a half-space times the line to a half-space -/

section HalfSpaceProdReal

variable {k n : ℕ} [NeZero k] [NeZero n] (e : Fin k ⊕ Fin 1 ≃ Fin n) (he : e (Sum.inl 0) = 0)

namespace HalfSpaceProdRealOverHalfSpace

variable (P : Type*) [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanHalfSpace k) ℝ) P]

/-- The space `HalfSpaceProdRealOverHalfSpace e he P` is orientable exactly when `P` is. -/
theorem isOrientable_iff [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) 1 P] :
    IsOrientableB (𝓡∂ n) (HalfSpaceProdRealOverHalfSpace e he P) ↔
      IsOrientableB ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) P :=
  (isOrientable_congr_diffeomorph le_rfl (diffeomorph e he P 1)).symm

/-- The orientation of `HalfSpaceProdRealOverHalfSpace e he P` that corresponds to an orientation
of `P`: the identity map carries one to the other. -/
abbrev orientation {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace k) ℝ) P]
    [IsManifold ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) 1 P] (o : Orientation ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) P) :
    Orientation (𝓡∂ n) (HalfSpaceProdRealOverHalfSpace e he P) :=
  ModelChange.orientation (contMDiffOn_halfSpaceProdReal e he 1 _)
    (contMDiffOn_halfSpaceProdReal_symm e he 1 _) o

end HalfSpaceProdRealOverHalfSpace

end HalfSpaceProdReal

end Manifold

namespace Manifold3

/-! ### The product of the torus and the line -/

/-- The bijection of coordinates `(x, y; t) ↦ (x, y, t)` used to chart the product of a surface
and the line, and the mapping torus of a surface, over the half-space of dimension three. -/
def bundleCoord : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  finSumFinEquiv

/-- The coordinate `0` of the surface is the coordinate `0` of the 3-manifold. -/
theorem bundleCoord_inl_zero : bundleCoord (Sum.inl 0) = 0 := rfl

/-- The product `S¹ × S¹ × ℝ` of the torus and the line, charted over the half-space of dimension
three: a noncompact 3-manifold without boundary. -/
abbrev TorusLine : Type :=
  HalfSpaceProdRealOverHalfSpace bundleCoord bundleCoord_inl_zero (TorusOverHalfSpace × ℝ)

namespace TorusLine

/-- The identity map from the product `(S¹ × S¹) × ℝ` with its product smooth structure onto
`TorusLine`, as a diffeomorphism. -/
def ofProd : ((Circle × Circle) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ), 𝓡∂ 3⟯ TorusLine :=
  (prodCongrDiffeomorph TorusOverHalfSpace.ofProd (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans
    (HalfSpaceProdRealOverHalfSpace.diffeomorph bundleCoord bundleCoord_inl_zero
      (TorusOverHalfSpace × ℝ) ∞)

/-- The point of `S¹ × S¹ × ℝ` with the three given coordinates. -/
def mk (a b : Circle) (t : ℝ) : TorusLine := ofProd ((a, b), t)

/-- The homeomorphism of `TorusLine` with the product `(S¹ × S¹) × ℝ`. -/
def toProd : TorusLine ≃ₜ (Circle × Circle) × ℝ :=
  ofProd.toHomeomorph.symm

/-- The point `mk a b t` has coordinates `((a, b), t)`. -/
theorem toProd_mk (a b : Circle) (t : ℝ) : toProd (mk a b t) = ((a, b), t) := rfl

/-- The point with coordinates `((a, b), t)` is `mk a b t`. -/
theorem toProd_symm_apply (p : (Circle × Circle) × ℝ) :
    toProd.symm p = mk p.1.1 p.1.2 p.2 := rfl

/-- The standard orientation of `S¹ × S¹ × ℝ`: the product of the standard orientation of the
torus and the standard orientation of the line, in this order. -/
def orientation : Orientation (𝓡∂ 3) TorusLine :=
  HalfSpaceProdRealOverHalfSpace.orientation bundleCoord bundleCoord_inl_zero
    (TorusOverHalfSpace.orientation.prod realLine)

/-- The identification of `(S¹ × S¹) × ℝ` with `TorusLine` carries the product orientation to the
standard orientation. -/
theorem preserves_ofProd :
    (Surface.torusOrientation.prod realLine).Preserves orientation ofProd := by
  have h1 : (Surface.torusOrientation.prod realLine).Preserves
      (TorusOverHalfSpace.orientation.prod realLine)
      (prodCongrDiffeomorph TorusOverHalfSpace.ofProd (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) :=
    Orientation.Preserves.prodMap TorusOverHalfSpace.preserves_ofProd
      (Orientation.preserves_diffeomorph_refl _)
      (TorusOverHalfSpace.ofProd.mdifferentiable (by simp))
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).mdifferentiable (by simp))
  have h2 : (TorusOverHalfSpace.orientation.prod realLine).Preserves orientation
      (HalfSpaceProdRealOverHalfSpace.diffeomorph bundleCoord bundleCoord_inl_zero
        (TorusOverHalfSpace × ℝ) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Orientation.Preserves.diffeomorph_trans h1 h2

/-- `S¹ × S¹ × ℝ` is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) TorusLine :=
  ⟨orientation⟩

/-- `S¹ × S¹ × ℝ` is a smooth manifold over the half-space of dimension three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ TorusLine := inferInstance

/-- `S¹ × S¹ × ℝ` has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) TorusLine := inferInstance

/-- The boundary of `S¹ × S¹ × ℝ` is empty. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary TorusLine = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- `S¹ × S¹ × ℝ` is not compact. -/
theorem not_compactSpace : ¬ CompactSpace TorusLine := by
  intro h
  have h1 : CompactSpace ((Circle × Circle) × ℝ) := toProd.compactSpace
  have h2 : IsCompact (univ : Set ℝ) := by
    have h3 := (isCompact_univ (X := (Circle × Circle) × ℝ)).image
      (continuous_snd (X := Circle × Circle) (Y := ℝ))
    rwa [image_univ, range_eq_univ.2 Prod.snd_surjective] at h3
  exact not_compactSpace_iff.2 inferInstance ⟨h2⟩

/-- `S¹ × S¹ × ℝ` is connected. -/
theorem connectedSpace : ConnectedSpace TorusLine := inferInstance

/-- `S¹ × S¹ × ℝ` is Hausdorff. -/
theorem t2Space : T2Space TorusLine := inferInstance

/-- `S¹ × S¹ × ℝ` is second countable. -/
theorem secondCountableTopology : SecondCountableTopology TorusLine := inferInstance

/-- `S¹ × S¹ × ℝ` is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 TorusLine :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

end TorusLine

/-! ### The torus slice of `S¹ × S¹ × ℝ` -/

namespace TorusLine

/-- The torus `S¹ × S¹ × {0}` in `S¹ × S¹ × ℝ`: the points whose last coordinate is `0`. -/
def slice : Set TorusLine := {p | (toProd p).2 = 0}

/-- The homeomorphism from `(S¹ × S¹) × ℝ` carries the slice `(S¹ × S¹) × {0}` onto the torus
slice. -/
theorem toProd_symm_image_slice :
    toProd.symm '' {p : (Circle × Circle) × ℝ | p.2 = 0} = slice := by
  rw [toProd.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
  rfl

/-- The slice `(S¹ × S¹) × {0}` of `(S¹ × S¹) × ℝ` is the image of the torus. -/
theorem range_prodMk_zero :
    (range fun x : Circle × Circle => (x, (0 : ℝ))) = {p : (Circle × Circle) × ℝ | p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl (Eq.symm hp)⟩

/-- The point `mk a b 0` lies on the torus slice. -/
theorem mk_zero_mem_slice (a b : Circle) : mk a b 0 ∈ slice := rfl

/-- The torus slice is not empty. -/
theorem slice_nonempty : slice.Nonempty := ⟨mk 1 1 0, mk_zero_mem_slice 1 1⟩

/-- The torus slice is compact. -/
theorem isCompact_slice : IsCompact slice := by
  rw [← toProd_symm_image_slice, ← range_prodMk_zero]
  exact (isCompact_range (Continuous.prodMk_left (0 : ℝ))).image toProd.symm.continuous

/-- The torus slice is connected. -/
theorem isConnected_slice : IsConnected slice := by
  rw [← toProd_symm_image_slice, ← range_prodMk_zero]
  exact (isConnected_range (Continuous.prodMk_left (0 : ℝ))).image _
    toProd.symm.continuous.continuousOn

/-- The torus slice is a properly embedded surface of `S¹ × S¹ × ℝ`. -/
theorem isProperSubmanifold_slice : TopManifold.IsProperSubmanifold 3 2 slice := by
  have h : TopManifold.IsProperSubmanifold 3 2
      ((univ : Set (Circle × Circle)) ×ˢ ({0} : Set ℝ)) :=
    TopManifold.isProperSubmanifold_prod_singleton (k := 2) (m := 1)
      TopManifold.exists_chart_circle_prod_circle
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  have h1 : ((univ : Set (Circle × Circle)) ×ˢ ({0} : Set ℝ)) =
      {p : (Circle × Circle) × ℝ | p.2 = 0} := by
    ext p
    simp
  rw [← toProd_symm_image_slice, ← h1]
  exact h.image_homeomorph toProd.symm

/-- The torus slice is bicollared. -/
theorem isBicollared_slice :
    Topology.IsBicollared (Subtype.val : ↥slice → TorusLine) := by
  have key : ∀ T : Set TorusLine,
      toProd.symm '' (range fun x : Circle × Circle => (id (x, (0 : ℝ)) : _ × ℝ)) = T →
      Topology.IsBicollared (Subtype.val : ↥T → TorusLine) := by
    rintro _ rfl
    exact Transport.isBicollared_image toProd.symm
      (Slice.isBicollared_subtypeVal_range_collar (c := id) Topology.IsEmbedding.id)
  refine key _ ?_
  rw [← toProd_symm_image_slice, ← range_prodMk_zero]
  rfl

/-- `S¹ × S¹ × ℝ` has no boundary point, for the intrinsic boundary of a topological
3-manifold. -/
theorem topBoundary_eq_empty : TopManifold.boundary 3 TorusLine = ∅ := by
  rw [TopManifold.boundary_eq_modelBoundary, boundary_eq_empty]

/-- The torus slice is two-sided: it has a bicollar neighbourhood in `S¹ × S¹ × ℝ`. -/
theorem isTwoSided_slice : IsTwoSided slice := by
  have h : IsTwoSided (range fun x : Circle × Circle => toProd.symm (x, (0 : ℝ))) :=
    isTwoSided_of_isOpenEmbedding_real_of_disjoint (c := toProd.symm)
      toProd.symm.isOpenEmbedding (by rw [topBoundary_eq_empty]; exact disjoint_empty _)
  have h1 : (range fun x : Circle × Circle => toProd.symm (x, (0 : ℝ))) = slice := by
    rw [← toProd_symm_image_slice, ← range_prodMk_zero, ← range_comp]
    rfl
  rwa [h1] at h

/-- The torus slice is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_slice : Nonempty (↥slice ≃ₜ Circle × Circle) := by
  have he : Topology.IsEmbedding fun x : Circle × Circle => toProd.symm (x, (0 : ℝ)) :=
    toProd.symm.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have h1 : (range fun x : Circle × Circle => toProd.symm (x, (0 : ℝ))) = slice := by
    rw [← toProd_symm_image_slice, ← range_prodMk_zero, ← range_comp]
    rfl
  exact ⟨(Homeomorph.setCongr h1.symm).trans he.toHomeomorph.symm⟩

/-- The torus slice does not bound a ball: it is not a sphere. -/
theorem not_boundsBall_slice : ¬ BoundsBall slice := by
  intro hb
  obtain ⟨e⟩ := Slice.nonempty_homeomorph_sphere_of_boundsBall hb
  obtain ⟨e'⟩ := nonempty_homeomorph_slice
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact Surface.not_simplyConnectedSpace_torus
    (e'.symm.trans e).toHomotopyEquiv.simplyConnectedSpace

/-- The torus slice is not boundary-parallel: `S¹ × S¹ × ℝ` has no boundary. -/
theorem not_isBoundaryParallel_slice : ¬ IsBoundaryParallel slice := by
  rw [isBoundaryParallel_iff_of_boundary_eq topBoundary_eq_empty]
  exact Slice.not_isBoundaryParallelRel_empty slice_nonempty

/-- The torus slice satisfies the loop condition of incompressibility: `S¹ × S¹ × ℝ` retracts
onto it. -/
theorem isLoopIncompressible_slice : IsLoopIncompressible slice := by
  rw [← toProd_symm_image_slice, Transport.isLoopIncompressible_image_iff]
  exact LevelTorus.isLoopIncompressible_level 0

/-- The torus slice is incompressible: a torus is neither a sphere, nor a projective plane, nor
a disc, and the slice satisfies the loop condition. -/
theorem isIncompressible_slice : IsIncompressible slice :=
  isLoopIncompressible_slice.isIncompressible_of_torus isTopologicalManifold
    nonempty_homeomorph_slice

/-- The torus slice is boundary-incompressible: `S¹ × S¹ × ℝ` has no boundary. -/
theorem isBoundaryIncompressible_slice : IsBoundaryIncompressible slice :=
  isBoundaryIncompressible_of_boundary_eq_empty topBoundary_eq_empty _

/-- `S¹ × S¹ × ℝ` is irreducible: a sphere in it lifts to the universal cover `ℝ³`, where it
bounds a ball by Alexander's theorem, and that ball is disjoint from its translates. -/
theorem isIrreducible : IsIrreducible TorusLine :=
  IsIrreducible.of_isOpenEmbedding (M := (Circle × Circle) × ℝ)
    (fun _ hc => exists_ball_of_bicollar_torus_prod_real hc) fun _ _ =>
    ⟨toProd.symm, toProd.symm.isOpenEmbedding, by simp⟩

end TorusLine

/-! ### The torus bundle of the reflection -/

/-- The reflection `(a, b) ↦ (a, b⁻¹)` of the torus `S¹ × S¹`, as a diffeomorphism. -/
def torusReflection :
    (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) where
  toFun x := (x.1, x.2⁻¹)
  invFun x := (x.1, x.2⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.inv
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.inv

/-- The reflection of the torus sends `(a, b)` to `(a, b⁻¹)`. -/
theorem torusReflection_apply (x : Circle × Circle) : torusReflection x = (x.1, x.2⁻¹) := rfl

/-- The reflection of the torus reverses its standard orientation. -/
theorem reverses_torusReflection :
    Surface.torusOrientation.Reverses Surface.torusOrientation torusReflection := by
  have h := Surface.reverses_torusOrientation_linMap (a := 1) (b := 0) (c := 0) (d := -1)
    (by norm_num)
  have h1 : (torusReflection : Circle × Circle → Circle × Circle) = Torus.linMap 1 0 0 (-1) := by
    funext x
    simp [Torus.linMap, torusReflection_apply]
  rw [h1]
  exact h

end Manifold3

namespace Manifold.TorusOverHalfSpace

/-- The reflection `mk a b ↦ mk a b⁻¹` of the torus charted over the half-plane, as a
diffeomorphism. -/
def reflection : TorusOverHalfSpace ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ TorusOverHalfSpace :=
  (ofProd.symm.trans Manifold3.torusReflection).trans ofProd

/-- The reflection sends `mk a b` to `mk a b⁻¹`. -/
theorem reflection_mk (a b : Circle) : reflection (mk a b) = mk a b⁻¹ := rfl

/-- The reflection of the torus charted over the half-plane reverses its standard orientation. -/
theorem reverses_reflection : orientation.Reverses orientation reflection := by
  have h1 : orientation.Preserves Surface.torusOrientation ofProd.symm :=
    preserves_ofProd.diffeomorph_symm
  have h2 : Surface.torusOrientation.Preserves (-Surface.torusOrientation)
      Manifold3.torusReflection :=
    Manifold3.reverses_torusReflection
  have h3 : (-Surface.torusOrientation).Preserves (-orientation) ofProd :=
    Orientation.preserves_neg_neg_iff.2 preserves_ofProd
  exact Orientation.Preserves.diffeomorph_trans (Orientation.Preserves.diffeomorph_trans h1 h2) h3

/-- The reflection of the torus charted over the half-plane does not preserve its standard
orientation. -/
theorem not_preserves_reflection : ¬ orientation.Preserves orientation reflection := fun h =>
  (h (mk 1 1)).not_neg (reverses_reflection (mk 1 1))

end Manifold.TorusOverHalfSpace

namespace Manifold3

/-- The torus bundle over the circle whose monodromy is the reflection `(a, b) ↦ (a, b⁻¹)` of the
torus: the quotient of `S¹ × S¹ × ℝ` by the identifications `(a, b, t) ∼ (a, b⁻¹, t + 1)`, charted
over the half-space of dimension three.  It is a closed 3-manifold which is not orientable. -/
abbrev ReflectionTorusBundle : Type :=
  HalfSpaceProdRealOverHalfSpace bundleCoord bundleCoord_inl_zero
    (MappingTorusB TorusOverHalfSpace.reflection.toHomeomorph)

namespace ReflectionTorusBundle

/-- The identity map from the mapping torus of the reflection, with the smooth structure pushed
forward from `S¹ × S¹ × ℝ`, onto the same space charted over the half-space, as a
diffeomorphism. -/
def ofMappingTorus : MappingTorusB TorusOverHalfSpace.reflection.toHomeomorph
    ≃ₘ^∞⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), 𝓡∂ 3⟯ ReflectionTorusBundle :=
  HalfSpaceProdRealOverHalfSpace.diffeomorph bundleCoord bundleCoord_inl_zero
    (MappingTorusB TorusOverHalfSpace.reflection.toHomeomorph) ∞

/-- The quotient map from the product of the torus and the line onto the torus bundle of the
reflection. -/
def proj (p : TorusOverHalfSpace × ℝ) : ReflectionTorusBundle :=
  ofMappingTorus (MappingTorusB.mk TorusOverHalfSpace.reflection.toHomeomorph p)

/-- The quotient map presents the torus bundle as the mapping torus of the reflection. -/
theorem isPresentation_proj :
    MappingTorusB.IsPresentation TorusOverHalfSpace.reflection.toHomeomorph proj :=
  (MappingTorusB.isPresentation_mk _).homeomorph_comp ofMappingTorus.toHomeomorph

/-- The gluing of the torus bundle: the point `(x, t)` and the point `(r x, t + 1)`, `r` the
reflection, have the same image. -/
theorem proj_reflection (x : TorusOverHalfSpace) (t : ℝ) :
    proj (TorusOverHalfSpace.reflection x, t + 1) = proj (x, t) :=
  isPresentation_proj.apply_apply_add_one x t

/-- Two points of the product have the same image in the torus bundle exactly when they differ by
a power of the reflection and the corresponding integer translation of the line. -/
theorem proj_eq_proj_iff {p p' : TorusOverHalfSpace × ℝ} :
    proj p = proj p' ↔
      ∃ n : ℤ, p' = ((TorusOverHalfSpace.reflection.toHomeomorph ^ n) p.1, p.2 + n) :=
  isPresentation_proj.apply_eq_iff

/-- The quotient map onto the torus bundle of the reflection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap proj :=
  isPresentation_proj.isCoveringMap

/-- The quotient map onto the torus bundle of the reflection is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ proj := fun p =>
  IsLocalDiffeomorphAt.comp (K := 𝓡∂ 3) (P := ReflectionTorusBundle)
    (MappingTorusB.isLocalDiffeomorph_mk TorusOverHalfSpace.reflection p)
    (ofMappingTorus.isLocalDiffeomorph _)

/-- The torus bundle of the reflection is a smooth manifold over the half-space of dimension
three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ ReflectionTorusBundle := inferInstance

/-- The torus bundle of the reflection is compact. -/
theorem compactSpace : CompactSpace ReflectionTorusBundle := inferInstance

/-- The torus bundle of the reflection is connected. -/
theorem connectedSpace : ConnectedSpace ReflectionTorusBundle := inferInstance

/-- The torus bundle of the reflection is Hausdorff. -/
theorem t2Space : T2Space ReflectionTorusBundle := inferInstance

/-- The torus bundle of the reflection is second countable. -/
theorem secondCountableTopology : SecondCountableTopology ReflectionTorusBundle := inferInstance

/-- The torus bundle of the reflection is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 ReflectionTorusBundle :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The boundary of the torus bundle of the reflection is empty. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary ReflectionTorusBundle = ∅ := by
  rw [HalfSpaceProdRealOverHalfSpace.boundary_eq,
    ← IsLocalDiffeomorph.image_boundary
      (MappingTorusB.isLocalDiffeomorph_mk TorusOverHalfSpace.reflection) (by simp)
      (MappingTorusB.mk_surjective _),
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty, image_empty]

/-- The torus bundle of the reflection has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) ReflectionTorusBundle :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty boundary_eq_empty

/-- The torus bundle of the reflection has no boundary point, for the intrinsic boundary of a
topological 3-manifold. -/
theorem topBoundary_eq_empty : TopManifold.boundary 3 ReflectionTorusBundle = ∅ := by
  rw [TopManifold.boundary_eq_modelBoundary, boundary_eq_empty]

/-- The mapping torus of the reflection of the torus is not orientable: an orientation would pull
back to the product orientation of `S¹ × S¹ × ℝ` or to its opposite, and the monodromy of a
mapping torus with such an orientation preserves the orientation of the fibre. -/
theorem not_isOrientable_mappingTorus :
    ¬ IsOrientableB ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (MappingTorusB TorusOverHalfSpace.reflection.toHomeomorph) := by
  rintro ⟨oM⟩
  have hq := MappingTorusB.isLocalDiffeomorph_mk TorusOverHalfSpace.reflection
  have hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1
      (MappingTorusB.mk TorusOverHalfSpace.reflection.toHomeomorph) :=
    hq.contMDiff.of_le (by simp)
  have hb : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (MappingTorusB.mk TorusOverHalfSpace.reflection.toHomeomorph) p) := fun p =>
    IsLocalDiffeomorphAt.bijective_mfderiv (hq p) (by simp)
  have ho := Orientation.preserves_comap oM _ hc hb
  have key : ∀ o' : Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (MappingTorusB TorusOverHalfSpace.reflection.toHomeomorph),
      ¬ (TorusOverHalfSpace.orientation.prod realLine).Preserves o'
        (MappingTorusB.mk TorusOverHalfSpace.reflection.toHomeomorph) := by
    intro o' h'
    have hmap : IsMappingTorusMap TorusOverHalfSpace.orientation TorusOverHalfSpace.reflection o'
        (MappingTorusB.mk TorusOverHalfSpace.reflection.toHomeomorph) :=
      isMappingTorusMap_iff.2 ⟨MappingTorusB.isPresentation_mk _, hq, h'⟩
    exact TorusOverHalfSpace.not_preserves_reflection hmap.preserves_self
  rcases Manifold.Orientation.eq_or_eq_neg (oM.comap _ hc hb)
    (TorusOverHalfSpace.orientation.prod realLine) with h | h
  · rw [h] at ho
    exact key oM ho
  · rw [h] at ho
    refine key (-oM) ?_
    rw [← Orientation.preserves_neg_neg_iff, Orientation.neg_neg]
    exact ho

/-- The torus bundle of the reflection is not orientable. -/
theorem not_isOrientable : ¬ IsOrientableB (𝓡∂ 3) ReflectionTorusBundle := by
  rw [HalfSpaceProdRealOverHalfSpace.isOrientable_iff]
  exact not_isOrientable_mappingTorus

/-- The torus bundle of the reflection is irreducible: a sphere in it lifts to `S¹ × S¹ × ℝ`,
where it bounds a ball, and that ball is disjoint from its translates. -/
theorem isIrreducible : IsIrreducible ReflectionTorusBundle := by
  have hs : Function.Surjective (Prod.map TorusOverHalfSpace.ofProd (id : ℝ → ℝ)) :=
    TorusOverHalfSpace.ofProd.surjective.prodMap Function.surjective_id
  have h1 : IsIrreducible (TorusOverHalfSpace × ℝ) :=
    IsIrreducible.of_isOpenEmbedding (M := (Circle × Circle) × ℝ)
      (fun _ hc => exists_ball_of_bicollar_torus_prod_real hc) fun _ _ =>
      ⟨Prod.map TorusOverHalfSpace.ofProd id,
        (TorusOverHalfSpace.ofProd.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
        by rw [hs.range_eq]; exact subset_univ _⟩
  exact fun c hc => exists_ball_of_bicollar_of_isPresentation isPresentation_proj h1 hc

end ReflectionTorusBundle

/-! ### The fibre of the torus bundle of the reflection -/

namespace ReflectionTorusBundle

/-- The fibre torus of the torus bundle of the reflection: the image of `S¹ × S¹ × {0}`. -/
def fibre : Set ReflectionTorusBundle := range fun x : TorusOverHalfSpace => proj (x, 0)

/-- The image of a point of `S¹ × S¹ × {0}` lies on the fibre. -/
theorem proj_zero_mem_fibre (x : TorusOverHalfSpace) : proj (x, 0) ∈ fibre := mem_range_self x

/-- The fibre is not empty. -/
theorem fibre_nonempty : fibre.Nonempty :=
  ⟨_, proj_zero_mem_fibre (TorusOverHalfSpace.mk 1 1)⟩

/-- The image of a point of `S¹ × S¹ × ℝ` lies on the fibre exactly when its last coordinate is
an integer. -/
theorem proj_mem_fibre_iff {p : TorusOverHalfSpace × ℝ} : proj p ∈ fibre ↔ ∃ n : ℤ, p.2 = n := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hx
    exact ⟨n, by rw [hn]; simp⟩
  · rintro ⟨n, hn⟩
    refine ⟨(TorusOverHalfSpace.reflection.toHomeomorph ^ (-n)) p.1, ?_⟩
    refine proj_eq_proj_iff.2 ⟨n, Prod.ext ?_ ?_⟩
    · change p.1 = (TorusOverHalfSpace.reflection.toHomeomorph ^ n)
        ((TorusOverHalfSpace.reflection.toHomeomorph ^ (-n)) p.1)
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
      rfl
    · simp [hn]

/-- The fibre is compact. -/
theorem isCompact_fibre : IsCompact fibre :=
  MappingTorusFibre.isCompact isPresentation_proj

/-- The fibre is connected. -/
theorem isConnected_fibre : IsConnected fibre :=
  MappingTorusFibre.isConnected isPresentation_proj

/-- The fibre is a properly embedded surface of the torus bundle. -/
theorem isProperSubmanifold_fibre : TopManifold.IsProperSubmanifold 3 2 fibre := by
  refine MappingTorusFibre.isProperSubmanifold (k := 2) isPresentation_proj (fun x => ?_)
    isCompact_fibre.isClosed
  obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle (TorusOverHalfSpace.ofProd.symm x)
  exact ⟨TorusOverHalfSpace.ofProd.toHomeomorph.symm.toOpenPartialHomeomorph.trans ψ,
    by simpa using hψ⟩

/-- The fibre is bicollared. -/
theorem isBicollared_fibre :
    Topology.IsBicollared (Subtype.val : ↥fibre → ReflectionTorusBundle) :=
  MappingTorusFibre.isBicollared isPresentation_proj

/-- The fibre is two-sided: it has a bicollar neighbourhood in the torus bundle. -/
theorem isTwoSided_fibre : IsTwoSided fibre :=
  MappingTorusFibre.isTwoSided isPresentation_proj topBoundary_eq_empty

/-- The fibre is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_fibre : Nonempty (↥fibre ≃ₜ Circle × Circle) :=
  ⟨(MappingTorusFibre.homeomorph isPresentation_proj).symm.trans
    TorusOverHalfSpace.ofProd.toHomeomorph.symm⟩

/-- The fibre does not bound a ball: it is not a sphere. -/
theorem not_boundsBall_fibre : ¬ BoundsBall fibre :=
  MappingTorusFibre.not_boundsBall isPresentation_proj fun _ =>
    Surface.not_simplyConnectedSpace_torus
      TorusOverHalfSpace.ofProd.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The fibre is not boundary-parallel: the torus bundle has no boundary. -/
theorem not_isBoundaryParallel_fibre : ¬ IsBoundaryParallel fibre := by
  rw [isBoundaryParallel_iff_of_boundary_eq topBoundary_eq_empty]
  exact Slice.not_isBoundaryParallelRel_empty fibre_nonempty

/-- The fibre satisfies the loop condition of incompressibility: a compressing disc lifts to
`S¹ × S¹ × ℝ`, which retracts onto each of its levels. -/
theorem isLoopIncompressible_fibre : IsLoopIncompressible fibre :=
  MappingTorusFibre.isLoopIncompressible isPresentation_proj

/-- The fibre is incompressible: a torus is neither a sphere, nor a projective plane, nor a
disc, and the fibre satisfies the loop condition. -/
theorem isIncompressible_fibre : IsIncompressible fibre :=
  isLoopIncompressible_fibre.isIncompressible_of_torus isTopologicalManifold
    nonempty_homeomorph_fibre

/-- The fibre is boundary-incompressible: the torus bundle has no boundary. -/
theorem isBoundaryIncompressible_fibre : IsBoundaryIncompressible fibre :=
  isBoundaryIncompressible_of_boundary_eq_empty topBoundary_eq_empty _

end ReflectionTorusBundle

end Manifold3
