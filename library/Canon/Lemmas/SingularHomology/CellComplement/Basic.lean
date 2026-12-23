import Canon.Lemmas.SingularHomology.MayerVietoris
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Acyclic subspaces and zeroth homology

* `SingularHomology.subspaceHomeomorph`: a subset `W'` of a subspace `T` which consists of the
  points of `T` lying in a subset `W` of `T` is, as a space, the subspace `W` of the ambient space.
* `SingularHomology.unionInterIso`: the intersection of two sets, seen inside their union, is their
  intersection.
* `AlgebraicTopology.pathConnectedSpace_of_mono_singularHomology₀ε`: a non-empty space whose
  augmentation of zeroth singular homology, with coefficients in a non-zero object, is a
  monomorphism is path-connected.
* `SingularHomology.IsAcyclic`: a subspace `A` of a space is *acyclic* for the coefficient object
  `R` when it has the homology of a point: it is path-connected and its singular homology with
  coefficients in `R` vanishes in every positive degree.
* `SingularHomology.IsAcyclic.pathConnectedSpace`: an acyclic subspace is a path-connected space.
* `SingularHomology.exists_section_singularHomology₀ε`: the augmentation of the zeroth homology of a
  non-empty space has a section.
-/

section

/-!
## Singular homology of open subsets of a space

Two tools for computing the singular homology of subsets of a fixed space `S`.

### The Mayer-Vietoris sequence of two open subsets

For open subsets `A`, `B` of `S` the Mayer-Vietoris sequence of the cover of `A ∪ B` by `A` and
`B`, with all terms written as homology of subspaces of `S`:

* `SingularHomology.unionMayerVietorisδ`: the connecting morphism
  `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)`;
* `SingularHomology.unionMayerVietoris_exact₁`, `SingularHomology.unionMayerVietoris_exact₃`:
  exactness at `H_n(A ∩ B)` and at `H_(n+1)(A ∪ B)`;
* `SingularHomology.mono_unionMayerVietorisδ`, `SingularHomology.epi_unionMayerVietorisδ`,
  `SingularHomology.mono_lift_map_subspaceInclusion`: the usual consequences when some of the
  terms vanish;
* `SingularHomology.unionMayerVietoris_exact_singularHomology₀ε`: for path-connected `A` and `B`
  the sequence `H_1(A ∪ B) ⟶ H_0(A ∩ B) ⟶ R` ending with the augmentation is exact.

### Compact supports

Singular chains with coefficients in a module are finitely supported functions on simplices
(`SingularHomology.chainLinearEquivFinsupp`), and a singular simplex has compact image.  Hence a
homology class of a subset `W` which dies in the union of a directed family of open sets already
dies in one member of the family (`SingularHomology.exists_map_subspaceInclusion_eq_zero`).
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

namespace SingularHomology

section Ambient

variable {S : Type w} [TopologicalSpace S]

/-- A subset `W'` of a subspace `T` which consists of the points of `T` lying in a subset `W` of
`T` is, as a space, the subspace `W` of the ambient space. -/
def subspaceHomeomorph {T W : Set S} (W' : Set ↥T) (hWT : W ⊆ T)
    (h : ∀ x : ↥T, x ∈ W' ↔ (x : S) ∈ W) : ↥W' ≃ₜ ↥W where
  toFun x := ⟨x.1.1, (h x.1).1 x.2⟩
  invFun a := ⟨⟨a.1, hWT a.2⟩, (h _).2 a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Ambient

section Union

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S] (A B : Set S)

/-- Two open sets cover their union by open subsets of the union. -/
theorem interior_preimage_union_eq_univ (hA : IsOpen A) (hB : IsOpen B) :
    interior (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∪ interior (Subtype.val ⁻¹' B : Set ↥(A ∪ B))
      = Set.univ := by
  rw [(hA.preimage continuous_subtype_val).interior_eq,
    (hB.preimage continuous_subtype_val).interior_eq, Set.eq_univ_iff_forall]
  exact fun x => x.2

/-- The intersection of two sets, seen inside their union, is their intersection. -/
def unionInterIso :
    TopCat.of ↥((Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' B) ≅ TopCat.of ↥(A ∩ B) :=
  TopCat.isoOfHomeo (subspaceHomeomorph _
    (Set.inter_subset_left.trans Set.subset_union_left) fun _ => Iff.rfl)

end Union

end SingularHomology

end

section

/-!
## Complements of embedded cells

Let `S` be a Hausdorff space in which the complement of every point is acyclic, such as a sphere.
This part proves that the complement of every embedded cube, in particular of every embedded arc,
is again acyclic.  No tameness is assumed: the cubes are images of arbitrary injective continuous
maps.

* `AlgebraicTopology.pathConnectedSpace_of_mono_singularHomology₀ε`: a non-empty space whose
  augmentation `H_0(X) ⟶ R` is a monomorphism, for a non-zero coefficient object `R`, is
  path-connected.
* `SingularHomology.IsAcyclic`: a subspace is acyclic for a coefficient object when it is
  path-connected and has no homology in positive degrees.
* `SingularHomology.eq_zero_of_forall_map_subspaceInclusion_slabCompl_eq_zero`: the key lemma.
  For an injective continuous map `h` from `Q × [0, 1]`, with `Q` compact, a homology class of the
  complement of the image which dies in the complement of every slice `h(Q × {p})` is zero,
  provided these complements have no homology one degree higher.
* `SingularHomology.isAcyclic_slabCompl_univ`: if the complements of all slices are acyclic, so is
  the complement of the image.
* `SingularHomology.isAcyclic_compl_range_cube`, `SingularHomology.isAcyclic_compl_range_arc`:
  complements of embedded cubes and arcs are acyclic.

The key lemma is proved as usual.  By compact supports the class dies in the complement of the
part of the image over a neighbourhood of each parameter; the interval is cut into finitely many
pieces on which this holds, and the pieces are put together one at a time with the Mayer-Vietoris
sequence of the two open sets which are the complements of the parts of the image over `[0, c]`
and over `[c, d]`: their intersection is the complement of the part over `[0, d]` and their union
the complement of the slice at `c`.
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Set
open scoped unitInterval Topology

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- If the augmentation of the zeroth singular homology of a space with coefficients in a
non-zero object is a monomorphism, the space has at most one path component. -/
theorem subsingleton_zerothHomotopy_of_mono_singularHomology₀ε (X : TopCat.{w}) {R : C}
    (hR : ¬ IsZero R) [Mono (X.singularHomology₀ε R)] : Subsingleton (ZerothHomotopy X) := by
  classical
  refine ⟨fun a b => ?_⟩
  by_contra hab
  have hm : Mono (Sigma.desc fun _ : ZerothHomotopy X => 𝟙 R) := by
    have h : Sigma.desc (fun _ : ZerothHomotopy X => 𝟙 R)
        = (X.singularHomology₀Iso R).inv ≫ X.singularHomology₀ε R := by
      rw [← X.singularHomology₀Iso_sigma_desc_id R, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  have hι : Sigma.ι (fun _ : ZerothHomotopy X => R) a
      = Sigma.ι (fun _ : ZerothHomotopy X => R) b := by
    rw [← cancel_mono (Sigma.desc fun _ : ZerothHomotopy X => 𝟙 R), Sigma.ι_desc, Sigma.ι_desc]
  have h1 := congrArg (fun φ => φ ≫ Sigma.desc fun c : ZerothHomotopy X =>
    if c = a then 𝟙 R else 0) hι
  simp only [Sigma.ι_desc, if_true, if_neg (Ne.symm hab)] at h1
  exact hR ((IsZero.iff_id_eq_zero R).2 h1)

/-- A non-empty space whose augmentation of zeroth singular homology, with coefficients in a
non-zero object, is a monomorphism is path-connected. -/
theorem pathConnectedSpace_of_mono_singularHomology₀ε (X : TopCat.{w}) [Nonempty X] {R : C}
    (hR : ¬ IsZero R) [Mono (X.singularHomology₀ε R)] : PathConnectedSpace X := by
  have := subsingleton_zerothHomotopy_of_mono_singularHomology₀ε X hR
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨inferInstance, this⟩

end AlgebraicTopology

namespace SingularHomology

section Acyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C) {S : Type w} [TopologicalSpace S]

/-- A subspace `A` of a space is *acyclic* for the coefficient object `R` when it has the homology
of a point: it is path-connected and its singular homology with coefficients in `R` vanishes in
every positive degree. -/
def IsAcyclic (A : Set S) : Prop :=
  IsPathConnected A ∧
    ∀ i : ℕ, i ≠ 0 → IsZero (((singularHomologyFunctor C i).obj R).obj (TopCat.of ↥A))

variable {R} in
/-- An acyclic subspace is a path-connected space. -/
theorem IsAcyclic.pathConnectedSpace {A : Set S} (h : IsAcyclic R A) : PathConnectedSpace ↥A :=
  isPathConnected_iff_pathConnectedSpace.1 h.1

end Acyclic

end SingularHomology

end

section

/-!
## Complements of embedded spheres

Let `S` be a Hausdorff space in which the complement of every point is acyclic, such as a sphere.
This part computes the homology of the complement of an embedded sphere in `S`, in terms of the
homology of `S`.  No tameness is assumed.

### Gluing

* `SingularHomology.IsReducedHomology R X i G`: the object `G` is the reduced homology of the
  subspace `X` in degree `i`: the homology itself for `i > 0`, a kernel of the augmentation for
  `i = 0`.
* `SingularHomology.IsReducedHomology.inter_of_union`: for acyclic open sets `A`, `B` the
  reduced homology of `A ∩ B` in degree `i` is that of `A ∪ B` in degree `i + 1`.
* `SingularHomology.IsReducedHomology.nonempty_iso_biprod`: the zeroth homology of a non-empty
  subspace is the sum of its reduced homology and the coefficient object.
* `SingularHomology.IsSphereLike R k K`: the set `K` is obtained from the empty set by `k`
  suspensions, a suspension of `K` being a union of two closed sets with acyclic complements
  which meet in `K`.
* `SingularHomology.IsSphereLike.isReducedHomology`: then the reduced homology of the complement
  of `K` in degree `i` is the reduced homology of the whole space in degree `i + k`; see also
  `SingularHomology.IsSphereLike.nonempty_iso`,
  `SingularHomology.IsSphereLike.mono_singularHomology₀ε`,
  `SingularHomology.IsSphereLike.nonempty_compl` and
  `SingularHomology.IsSphereLike.isPathConnected_compl`.

### Embedded circles and spheres

* `SingularHomology.isSphereLike_range_circle`: an embedded circle is obtained from the empty set
  by two suspensions (two arcs meeting in two points).
* `Metric.hemisphereMap`, `Metric.equatorMap`: the unit sphere of a real inner product space is
  the union of two closed hemispheres, each the injective image of the closed unit ball of a
  hyperplane, which meet in the unit sphere of the hyperplane.
* `Metric.nonempty_homeomorph_closedBall_cube`: the closed unit ball of a real normed space of
  dimension `m` is homeomorphic to the cube `[0, 1]^m`.
* `SingularHomology.isSphereLike_range_sphere`: the image of an injective continuous map from the
  unit sphere of a real inner product space of dimension `m` is obtained from the empty set by
  `m` suspensions.
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Set Metric Module
open scoped unitInterval Topology InnerProductSpace

namespace SingularHomology

section Gluing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S]

/-- The augmentation of the zeroth homology of a non-empty space has a section. -/
theorem exists_section_singularHomology₀ε (X : Type w) [TopologicalSpace X] [Nonempty X] :
    ∃ s : R ⟶ ((singularHomologyFunctor C 0).obj R).obj (TopCat.of X),
      s ≫ (TopCat.of X).singularHomology₀ε R = 𝟙 R := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨inv ((TopCat.of PUnit.{w + 1}).singularHomology₀ε R) ≫
    ((singularHomologyFunctor C 0).obj R).map
      (TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} x)), ?_⟩
  rw [Category.assoc, singularHomologyFunctor_map_singularHomology₀ε, IsIso.inv_hom_id]

end Gluing

end SingularHomology

end
