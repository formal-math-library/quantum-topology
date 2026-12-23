/-
Tests for atoroidal 3-manifolds.
-/
import Canon.Manifold3.Atoroidal
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.DigitalCircle
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Tests for `Manifold3.IsAtoroidal`

Examples.  The product of the torus and a closed interval: every map slides into the level zero.
Every simply connected space, for instance a point, where no map from the torus is injective on
fundamental groups.  Non-examples.  The three-torus, which has an injective torus and no boundary,
and the product of the torus with the line; the product of two four-point
circles, whose injective tori are all singular.  Property.  The notion is invariant under
homeomorphisms.
-/

namespace Manifold3.AtoroidalSanity

open Set
open scoped unitInterval

/-- The inclusion of the torus as a slice of a product. -/
noncomputable def slice {Y : Type*} [TopologicalSpace Y] (y : Y) :
    C(Circle × Circle, (Circle × Circle) × Y) :=
  ⟨fun x => (x, y), by fun_prop⟩

/-- A slice is injective on fundamental groups. -/
theorem injective_map_slice {Y : Type*} [TopologicalSpace Y] (y : Y) (p : Circle × Circle) :
    Function.Injective (FundamentalGroup.map (slice y) p) :=
  FundamentalGroup.map_injective_of_leftInverse _ ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) p

/-- Example: the product of the torus and a closed interval is atoroidal. -/
theorem isAtoroidal_thickened : IsAtoroidal ((Circle × Circle) × unitInterval) := by
  intro f _
  refine ⟨⟨fun p => ((f p).1, 0), by fun_prop⟩, ⟨{
    toFun := fun q => ((f q.2).1, unitInterval.symm q.1 * (f q.2).2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩, fun p => ?_⟩
  rw [TopManifold.boundary_torus_prod_unitInterval]
  exact Or.inl rfl

/-- Example: a simply connected space is atoroidal, no torus in it being injective on
fundamental groups. -/
theorem isAtoroidal_of_simplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] : IsAtoroidal X := by
  intro f hf
  let loop : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun := fun t => (1, Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact absurd (hf (1, 1)) (FundamentalGroup.not_injective_map_of_path f loop
    (Path.not_homotopic_refl_of_circle_exp loop ⟨Prod.snd, continuous_snd⟩ fun _ => rfl)
    (SimplyConnectedSpace.paths_homotopic _ _))

/-- A point is atoroidal. -/
theorem isAtoroidal_point : IsAtoroidal Unit :=
  isAtoroidal_of_simplyConnectedSpace Unit

/-- A space without boundary that contains a torus injective on fundamental groups is not
atoroidal. -/
theorem not_isAtoroidal_of_boundary_eq_empty {Y : Type*} [TopologicalSpace Y] (y : Y)
    (h : TopManifold.boundary 3 ((Circle × Circle) × Y) = ∅) :
    ¬ IsAtoroidal ((Circle × Circle) × Y) := fun ha => by
  obtain ⟨g, -, hg⟩ := ha (slice y) (injective_map_slice y)
  simpa [h] using hg (1, 1)

/-- Non-example: the three-torus. -/
theorem not_isAtoroidal_threeTorus : ¬ IsAtoroidal ((Circle × Circle) × Circle) :=
  not_isAtoroidal_of_boundary_eq_empty 1 TopManifold.boundary_torus_prod_circle

/-- Non-example with singular tori only: no torus embeds in the product of two digital circles,
yet one maps there injectively on fundamental groups, so that it is not atoroidal. -/
theorem not_isAtoroidal_digitalTorus : ¬ IsAtoroidal (DigitalCircle × DigitalCircle) := fun h => by
  obtain ⟨g, -, hg⟩ := h DigitalCircle.torusMap DigitalCircle.injective_map_torusMap
  simpa [DigitalCircle.boundary_prod_eq_empty] using hg (1, 1)

/-- The middle level of the thickened torus is a torus injective on fundamental groups outside
the boundary, and yet the thickened torus is atoroidal: the homotopy is needed. -/
theorem slice_half_notMem_boundary :
    slice (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) (1, 1) ∉
      TopManifold.boundary 3 ((Circle × Circle) × unitInterval) := by
  rw [TopManifold.boundary_torus_prod_unitInterval]
  rintro (h | h) <;> norm_num [slice, Subtype.ext_iff] at h

/-- Being atoroidal is invariant under homeomorphisms. -/
theorem isAtoroidal_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsAtoroidal X) : IsAtoroidal Y := by
  intro f hf
  obtain ⟨g, hfg, hg⟩ := h ((e.symm : C(Y, X)).comp f) fun p => by
    have := (FundamentalGroup.map_injective_of_leftInverse (e.symm : C(Y, X)) (e : C(X, Y))
      (fun y => e.apply_symm_apply y) (f p)).comp (hf p)
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ q =>
      induction b using Quotient.inductionOn with
      | _ q' => exact this hab
  refine ⟨(e : C(X, Y)).comp g, ?_, fun p => ?_⟩
  · have := (ContinuousMap.Homotopic.refl (e : C(X, Y))).comp hfg
    have he : (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp f) = f := by ext p; simp
    rwa [he] at this
  · rw [← TopManifold.image_boundary (n := 3) e]
    exact ⟨g p, hg p, rfl⟩

end Manifold3.AtoroidalSanity
