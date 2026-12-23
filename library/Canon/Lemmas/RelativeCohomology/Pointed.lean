/-
The cohomology of a space relative to a point, as a functor of pointed maps.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.TwoPoints

/-!
# Cohomology relative to a point and pointed maps

The cohomology of a space `X` relative to a point `x₀` is the reduced cohomology of the pointed
space `(X, x₀)`.  A continuous map `f : X → Y` with `f x₀ = y₀` pulls the classes of `(Y, y₀)`
back to classes of `(X, x₀)`; this file gives the pull-back a name and records that it is
functorial, that a constant map pulls every class back to zero, and that a homeomorphism pulls
back bijectively.

## Main definitions

* `AlgebraicTopology.relativeCohomology.pointedMap R M n f h`: the pull-back
  `H^n(Y, y₀; M) → H^n(X, x₀; M)` along a map `f` with `h : f x₀ = y₀`.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- A map that sends the point `x₀` to the point `y₀` maps the set `{x₀}` into `{y₀}`. -/
theorem mapsTo_singleton_of_eq {f : X → Y} {x₀ : X} {y₀ : Y} (h : f x₀ = y₀) :
    Set.MapsTo f {x₀} {y₀} := by
  rintro _ rfl
  exact h

/-- The pull-back `H^n(Y, y₀; M) → H^n(X, x₀; M)` of classes relative to a point along a
continuous map `f : X → Y` with `f x₀ = y₀`. -/
noncomputable def relativeCohomology.pointedMap (n : ℕ) (f : C(X, Y)) {x₀ : X} {y₀ : Y}
    (h : f x₀ = y₀) : relativeCohomology R Y M {y₀} n →ₗ[R] relativeCohomology R X M {x₀} n :=
  relativeCohomology.map R M n f (mapsTo_singleton_of_eq h)

/-- The pull-back along a composite of pointed maps is the composite of the pull-backs. -/
theorem relativeCohomology.pointedMap_pointedMap (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) {x₀ : X}
    {y₀ : Y} {z₀ : Z} (hf : f x₀ = y₀) (hg : g y₀ = z₀) (hgf : (g.comp f) x₀ = z₀)
    (c : relativeCohomology R Z M {z₀} n) :
    relativeCohomology.pointedMap R M n f hf (relativeCohomology.pointedMap R M n g hg c) =
      relativeCohomology.pointedMap R M n (g.comp f) hgf c :=
  relativeCohomology.map_map R M n g f _ _ c _

/-- The pull-back along the identity is the identity. -/
theorem relativeCohomology.pointedMap_id (n : ℕ) (x₀ : X) (h : ContinuousMap.id X x₀ = x₀)
    (c : relativeCohomology R X M {x₀} n) :
    relativeCohomology.pointedMap R M n (ContinuousMap.id X) h c = c := by
  rw [relativeCohomology.pointedMap, relativeCohomology.map_id, LinearMap.id_apply]

/-- The pull-back along a pointed map depends only on the map. -/
theorem relativeCohomology.pointedMap_congr (n : ℕ) {f g : C(X, Y)} {x₀ : X} {y₀ : Y}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (h : ∀ x, f x = g x) :
    relativeCohomology.pointedMap R M n f hf = relativeCohomology.pointedMap R M n g hg :=
  relativeCohomology.map_congr R M n _ _ (ContinuousMap.ext h)

/-- Pulling back along two pointed maps in turn is pulling back along a pointed map that is
their composite as a function. -/
theorem relativeCohomology.pointedMap_pointedMap_of_eq (n : ℕ) (g : C(Y, Z)) (f : C(X, Y))
    (k : C(X, Z)) {x₀ : X} {y₀ : Y} {z₀ : Z} (hf : f x₀ = y₀) (hg : g y₀ = z₀) (hk : k x₀ = z₀)
    (h : ∀ x, g (f x) = k x) (c : relativeCohomology R Z M {z₀} n) :
    relativeCohomology.pointedMap R M n f hf (relativeCohomology.pointedMap R M n g hg c) =
      relativeCohomology.pointedMap R M n k hk c := by
  have hgf : (g.comp f) x₀ = z₀ := (h x₀).trans hk
  rw [relativeCohomology.pointedMap_pointedMap R M n g f hf hg hgf c]
  exact congrArg (fun φ => φ c) (relativeCohomology.pointedMap_congr R M n hgf hk h)

/-- Pulling back along the two sides of a commutative square of pointed maps gives the same
result. -/
theorem relativeCohomology.pointedMap_pointedMap_comm {Y' : Type u} [TopologicalSpace Y'] (n : ℕ)
    (g : C(Y, Z)) (f : C(X, Y)) (g' : C(Y', Z)) (f' : C(X, Y')) {x₀ : X} {y₀ : Y} {y₀' : Y'}
    {z₀ : Z} (hf : f x₀ = y₀) (hg : g y₀ = z₀) (hf' : f' x₀ = y₀') (hg' : g' y₀' = z₀)
    (h : ∀ x, g (f x) = g' (f' x)) (c : relativeCohomology R Z M {z₀} n) :
    relativeCohomology.pointedMap R M n f hf (relativeCohomology.pointedMap R M n g hg c) =
      relativeCohomology.pointedMap R M n f' hf'
        (relativeCohomology.pointedMap R M n g' hg' c) := by
  have hgf : (g'.comp f') x₀ = z₀ := (congrArg g' hf').trans hg'
  rw [relativeCohomology.pointedMap_pointedMap R M n g' f' hf' hg' hgf c]
  exact relativeCohomology.pointedMap_pointedMap_of_eq R M n g f (g'.comp f') hf hg hgf h c

/-- The pull-back along a pointed map that is the identity as a function is the identity. -/
theorem relativeCohomology.pointedMap_of_forall_eq (n : ℕ) (f : C(X, X)) {x₀ : X}
    (h : f x₀ = x₀) (hf : ∀ x, f x = x) (c : relativeCohomology R X M {x₀} n) :
    relativeCohomology.pointedMap R M n f h c = c := by
  rw [relativeCohomology.pointedMap_congr R M n h (show ContinuousMap.id X x₀ = x₀ from rfl) hf,
    relativeCohomology.pointedMap_id]

/-- A map all of whose values are the base point pulls every class back to zero. -/
theorem relativeCohomology.pointedMap_of_forall_eq_pt (n : ℕ) (f : C(X, Y)) {x₀ : X} {y₀ : Y}
    (h : f x₀ = y₀) (hf : ∀ x, f x = y₀) (c : relativeCohomology R Y M {y₀} n) :
    relativeCohomology.pointedMap R M n f h c = 0 := by
  have hall : Set.MapsTo f Set.univ {y₀} := fun x _ => hf x
  have hid : Set.MapsTo (ContinuousMap.id X) {x₀} Set.univ := fun _ _ => trivial
  have hcomp : Set.MapsTo (f.comp (ContinuousMap.id X)) {x₀} {y₀} := mapsTo_singleton_of_eq h
  have h1 : relativeCohomology.pointedMap R M n f h c =
      relativeCohomology.map R M n (ContinuousMap.id X) hid
        (relativeCohomology.map R M n f hall c) := by
    rw [relativeCohomology.map_map R M n f (ContinuousMap.id X) hall hid c hcomp]
    exact congrArg (fun g => g c) (relativeCohomology.map_congr R M n
      (mapsTo_singleton_of_eq h) hcomp (ContinuousMap.ext fun _ => rfl))
  have := relativeCohomology.subsingleton_of_forall_mem R M (X := X) (S := Set.univ)
    (fun _ => trivial) n
  rw [h1, Subsingleton.elim (relativeCohomology.map R M n f hall c) 0, map_zero]

/-- The cohomology of a space with at most one point relative to its point vanishes. -/
theorem relativeCohomology.subsingleton_of_subsingleton [Subsingleton X] (x₀ : X) (n : ℕ) :
    Subsingleton (relativeCohomology R X M {x₀} n) :=
  relativeCohomology.subsingleton_of_forall_mem R M (fun x => Subsingleton.elim x x₀) n

/-- The cohomology of a space relative to a point vanishes if the space contracts to the point
by a homotopy that keeps the point fixed. -/
theorem relativeCohomology.subsingleton_of_basedContraction (n : ℕ) {x₀ : X}
    (K : C(unitInterval × X, X)) (h0 : ∀ x, K (0, x) = x) (h1 : ∀ x, K (1, x) = x₀)
    (hK : ∀ t, K (t, x₀) = x₀) : Subsingleton (relativeCohomology R X M {x₀} n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have hid : Set.MapsTo (ContinuousMap.id X) {x₀} {x₀} := fun _ h => h
  have hconst : (ContinuousMap.const X x₀) x₀ = x₀ := rfl
  have key := relativeCohomology.map_eq_of_homotopy R M n (f := ContinuousMap.id X)
    (g := ContinuousMap.const X x₀) hid (mapsTo_singleton_of_eq hconst) K h0 h1
    (fun t x hx => by
      rw [Set.mem_singleton_iff] at hx ⊢
      rw [hx]
      exact hK t)
  have h2 : c = relativeCohomology.map R M n (ContinuousMap.id X) hid c := by
    rw [relativeCohomology.map_id, LinearMap.id_apply]
  rw [h2, key]
  exact relativeCohomology.pointedMap_of_forall_eq_pt R M n _ hconst (fun _ => rfl) c

/-- A homeomorphism of pointed spaces pulls the classes relative to the base points back
bijectively. -/
theorem relativeCohomology.bijective_pointedMap_of_homeomorph (n : ℕ) (e : X ≃ₜ Y) {x₀ : X}
    {y₀ : Y} (h : e x₀ = y₀) :
    Function.Bijective (relativeCohomology.pointedMap R M n ⟨e, e.continuous⟩ h) := by
  have h' : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) y₀ = x₀ := by
    change e.symm y₀ = x₀
    rw [← h, e.symm_apply_apply]
  refine Function.bijective_iff_has_inverse.2
    ⟨relativeCohomology.pointedMap R M n ⟨e.symm, e.symm.continuous⟩ h', fun c => ?_, fun c => ?_⟩
  · rw [relativeCohomology.pointedMap_pointedMap R M n _ _ h' h
      (show ((⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩) y₀ = y₀ from
        e.apply_symm_apply y₀)]
    exact relativeCohomology.pointedMap_of_forall_eq R M n _ _ (fun y => e.apply_symm_apply y) c
  · rw [relativeCohomology.pointedMap_pointedMap R M n _ _ h h'
      (show ((⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩) x₀ = x₀ from
        e.symm_apply_apply x₀)]
    exact relativeCohomology.pointedMap_of_forall_eq R M n _ _ (fun x => e.symm_apply_apply x) c

end AlgebraicTopology
