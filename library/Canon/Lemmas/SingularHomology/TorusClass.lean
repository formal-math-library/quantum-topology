/-
The homology class carried by the torus.
-/
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.TorusCycle
import Canon.Lemmas.TopManifold.FlatChart
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The class carried by the torus

The torus `S¹ × S¹`, cut into eight triangles, carries a non-zero class in its second homology
group: its fundamental class.  The same holds for every slice `(S¹ × S¹) × {p}` of a product
`(S¹ × S¹) × P`, since the projection to the torus is a left inverse of the inclusion of the
slice.

## Main results

* `AlgebraicTopology.exists_planeChart_torus`: the torus is a surface.
* `AlgebraicTopology.exists_isSurfaceClass_torus`: the torus carries a non-zero class.
* `AlgebraicTopology.exists_isSurfaceClass_torus_range`: so does the image of the torus under a
  map with a continuous left inverse.
* `AlgebraicTopology.exists_isSurfaceClass_torus_prod_singleton`,
  `AlgebraicTopology.exists_isSurfaceClass_singleton_prod_torus`: so does each slice of a product
  of the torus with a space.
* `AlgebraicTopology.singularHomology_map_map_of_leftInverse`,
  `AlgebraicTopology.singularHomology_map_injective_of_leftInverse`: a map with a continuous left
  inverse is injective on singular homology, the left inverse undoing it.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

/-- A continuous map followed by a continuous left inverse induces the identity on integral
singular homology. -/
theorem singularHomology_map_map_of_leftInverse {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x)
    (a : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g)).hom
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom a) = a := by
  have h1 : TopCat.ofHom f ≫ TopCat.ofHom g = 𝟙 (TopCat.of X) := by
    ext x
    exact h x
  have h2 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f) ≫
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom g) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_id]
  have h3 := congrArg (fun k => k.hom a) h2
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    using h3

/-- A continuous map with a continuous left inverse induces an injective map on integral
singular homology. -/
theorem singularHomology_map_injective_of_leftInverse {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x) :
    Function.Injective ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom) := by
  intro a b hab
  rw [← singularHomology_map_map_of_leftInverse n f g h a,
    ← singularHomology_map_map_of_leftInverse n f g h b, hab]

/-- Every point of the torus `S¹ × S¹` has a chart into the plane. -/
theorem exists_planeChart_torus (y : Circle × Circle) :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)), y ∈ e.source :=
  ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) y.2)).trans
    (TopManifold.euclideanAppend 1 1).toOpenPartialHomeomorph, by simp⟩

/-- The torus carries a non-zero class in its second homology group: the class of the signed
sum of the eight triangles of `torusTriangle`. -/
theorem exists_isSurfaceClass_torus :
    ∃ α, α ≠ 0 ∧ IsSurfaceClass (Set.univ : Set (Circle × Circle)) α := by
  obtain ⟨z, hz, hne⟩ := exists_torus_cycle
  exact ⟨_, hne, IsSurfaceClass.of_fintype inferInstance
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ (Circle × Circle)).symm
      exists_planeChart_torus) torusTriangle torusSign
    (fun i => ((torusTriangle i).continuous.isClosedEmbedding
      (injective_torusTriangle i)).isEmbedding)
    iUnion_range_torusTriangle disjoint_torusTriangle torusTriangle_comp_stdFace_eq_or_disjoint
    z hz rfl⟩

/-- The image of the torus under a continuous map with a continuous left inverse carries a
non-zero class of the second homology group of the target. -/
theorem exists_isSurfaceClass_torus_range {Y : Type} [TopologicalSpace Y]
    (f : C(Circle × Circle, Y)) (g : C(Y, Circle × Circle)) (h : ∀ x, g (f x) = x) :
    ∃ α, α ≠ 0 ∧ IsSurfaceClass (Set.range f) α := by
  obtain ⟨α, hα, hS⟩ := exists_isSurfaceClass_torus
  have hf : Topology.IsEmbedding f :=
    Function.LeftInverse.isEmbedding (f := g) (g := f) h g.continuous f.continuous
  refine ⟨_, fun h0 => hα ?_, Set.image_univ ▸ hS.map f hf⟩
  exact singularHomology_map_injective_of_leftInverse 2 f g h (h0.trans (map_zero _).symm)

/-- Each slice `(S¹ × S¹) × {p}` of the product of the torus with a space carries a non-zero
class in the second homology group of the product. -/
theorem exists_isSurfaceClass_torus_prod_singleton {P : Type} [TopologicalSpace P] (p : P) :
    ∃ α, α ≠ 0 ∧
      IsSurfaceClass ((Set.univ : Set (Circle × Circle)) ×ˢ ({p} : Set P)) α := by
  have hr : Set.range (fun x : Circle × Circle => (x, p)) =
      (Set.univ : Set (Circle × Circle)) ×ˢ ({p} : Set P) := by
    ext ⟨x, q⟩
    simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact (congrArg Prod.snd hy).symm
    · rintro rfl
      exact ⟨x, rfl⟩
  exact hr ▸ exists_isSurfaceClass_torus_range
    (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
      C(Circle × Circle, (Circle × Circle) × P)) ContinuousMap.fst (fun x => rfl)

/-- Each slice `{p} × (S¹ × S¹)` of the product of a space with the torus carries a non-zero
class in the second homology group of the product. -/
theorem exists_isSurfaceClass_singleton_prod_torus {P : Type} [TopologicalSpace P] (p : P) :
    ∃ α, α ≠ 0 ∧
      IsSurfaceClass (({p} : Set P) ×ˢ (Set.univ : Set (Circle × Circle))) α := by
  have hr : Set.range (fun x : Circle × Circle => (p, x)) =
      ({p} : Set P) ×ˢ (Set.univ : Set (Circle × Circle)) := by
    ext ⟨q, x⟩
    simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact (congrArg Prod.fst hy).symm
    · rintro rfl
      exact ⟨x, rfl⟩
  exact hr ▸ exists_isSurfaceClass_torus_range
    (⟨fun x => (p, x), continuous_const.prodMk continuous_id⟩ :
      C(Circle × Circle, P × (Circle × Circle))) ContinuousMap.snd (fun x => rfl)

end AlgebraicTopology
