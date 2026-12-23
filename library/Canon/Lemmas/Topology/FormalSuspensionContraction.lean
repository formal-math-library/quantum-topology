/-
Formal suspensions of contractible pointed spaces.
-/
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.Topology.FormalSuspension

/-!
# Contractible pointed spaces and their formal suspensions

A pointed space that is contracted to its base point by a homotopy fixing the base point is
homotopy equivalent, as a pointed space, to a point. Its formal suspensions have no reduced
cohomology, and they are stably homotopy equivalent to every formal suspension of a one-point
space: the reduced suspensions of a one-point space are one-point spaces.

## Main results

* `PointedTopCat.subsingleton_iteratedSuspension`.
* `ContinuousMap.nonempty_basedHomotopyEquiv_of_contraction`.
* `Topology.FormalSuspension.stablyEquivalent_of_subsingleton`,
  `Topology.FormalSuspension.stablyEquivalent_of_contraction`,
  `Topology.FormalSuspension.subsingleton_reducedCohomology_of_contraction`.
-/

universe u v w

open CategoryTheory unitInterval AlgebraicTopology

namespace PointedTopCat

/-- The reduced suspension of a one-point space is a one-point space. -/
theorem subsingleton_suspension (X : PointedTopCat.{u}) [Subsingleton X.right] :
    Subsingleton (suspension.obj X).right :=
  ⟨fun a b => by
    induction a using Quot.ind with
    | mk p =>
      induction b using Quot.ind with
      | mk q =>
        exact Quot.sound ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩⟩

/-- The iterated reduced suspensions of a one-point space are one-point spaces. -/
theorem subsingleton_iteratedSuspension (X : PointedTopCat.{u}) [Subsingleton X.right] (n : ℕ) :
    Subsingleton ((iteratedSuspension n).obj X).right := by
  induction n with
  | zero => exact inferInstanceAs (Subsingleton X.right)
  | succ n ih => exact subsingleton_suspension ((iteratedSuspension n).obj X)

end PointedTopCat

namespace ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two pointed spaces with one point are homotopy equivalent as pointed spaces. -/
theorem nonempty_basedHomotopyEquiv_of_subsingleton [Subsingleton X] [Subsingleton Y] (x₀ : X)
    (y₀ : Y) : Nonempty (BasedHomotopyEquiv x₀ y₀) := by
  have hl : (ContinuousMap.const Y x₀).comp (ContinuousMap.const X y₀) = ContinuousMap.id X :=
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  have hr : (ContinuousMap.const X y₀).comp (ContinuousMap.const Y x₀) = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => Subsingleton.elim _ _
  refine ⟨⟨⟨ContinuousMap.const X y₀, rfl⟩, ⟨ContinuousMap.const Y x₀, rfl⟩, ?_, ?_⟩⟩
  · change HomotopicWith _ _ _
    rw [hl]
    exact HomotopicWith.refl _ fun _ hx => hx
  · change HomotopicWith _ _ _
    rw [hr]
    exact HomotopicWith.refl _ fun _ hx => hx

/-- A space that is contracted to the point `x₀` by a homotopy fixing `x₀` is homotopy
equivalent, as a pointed space, to every one-point space. -/
theorem nonempty_basedHomotopyEquiv_of_contraction [Subsingleton Y] (x₀ : X) (y₀ : Y)
    (K : C(unitInterval × X, X)) (h0 : ∀ x, K (0, x) = x) (h1 : ∀ x, K (1, x) = x₀)
    (hpt : ∀ u, K (u, x₀) = x₀) : Nonempty (BasedHomotopyEquiv x₀ y₀) := by
  have hr : (ContinuousMap.const X y₀).comp (ContinuousMap.const Y x₀) = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => Subsingleton.elim _ _
  refine ⟨⟨⟨ContinuousMap.const X y₀, rfl⟩, ⟨ContinuousMap.const Y x₀, rfl⟩, ⟨?_⟩, ?_⟩⟩
  · exact
      { toFun := fun q => K (σ q.1, q.2)
        continuous_toFun := K.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => by
          change K (σ 0, x) = x₀
          rw [unitInterval.symm_zero, h1]
        map_one_left := fun x => by
          change K (σ 1, x) = x
          rw [unitInterval.symm_one, h0]
        prop' := fun t x hx => by
          rw [Set.mem_singleton_iff] at hx ⊢
          rw [hx]
          exact hpt (σ t) }
  · change HomotopicWith _ _ _
    rw [hr]
    exact HomotopicWith.refl _ fun _ hx => hx

end ContinuousMap

namespace Topology

namespace FormalSuspension

/-- All formal suspensions of one-point spaces are stably homotopy equivalent. -/
theorem stablyEquivalent_of_subsingleton (P : PointedTopCat.{u}) (Q : PointedTopCat.{v})
    [Subsingleton P.right] [Subsingleton Q.right] (a b : ℤ) :
    StablyEquivalent ⟨P, a⟩ ⟨Q, b⟩ := by
  have := PointedTopCat.subsingleton_iteratedSuspension P (a - b).toNat
  have := PointedTopCat.subsingleton_iteratedSuspension Q (b - a).toNat
  refine ⟨(a - b).toNat, (b - a).toNat, ?_,
    ContinuousMap.nonempty_basedHomotopyEquiv_of_subsingleton _ _⟩
  change a - ((a - b).toNat : ℤ) = b - ((b - a).toNat : ℤ)
  omega

/-- A formal suspension of a space that is contracted to its base point by a homotopy fixing
the base point is stably homotopy equivalent to every formal suspension of a one-point
space. -/
theorem stablyEquivalent_of_contraction (E : FormalSuspension.{u})
    (K : C(unitInterval × E.space.right, E.space.right)) (h0 : ∀ x, K (0, x) = x)
    (h1 : ∀ x, K (1, x) = E.space.pt) (hpt : ∀ t, K (t, E.space.pt) = E.space.pt)
    (P : PointedTopCat.{v}) [Subsingleton P.right] (d : ℤ) : E.StablyEquivalent ⟨P, d⟩ :=
  (stablyEquivalent_of_basedHomotopyEquiv (E := E) (F := ⟨P, E.degree⟩) rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_contraction E.space.pt P.pt K h0 h1 hpt)).trans
    (stablyEquivalent_of_subsingleton P P E.degree d)

/-- A formal suspension of a space that is contracted to its base point by a homotopy fixing
the base point has no reduced cohomology. -/
theorem subsingleton_reducedCohomology_of_contraction (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (E : FormalSuspension.{u})
    (K : C(unitInterval × E.space.right, E.space.right)) (h0 : ∀ x, K (0, x) = x)
    (h1 : ∀ x, K (1, x) = E.space.pt) (hpt : ∀ t, K (t, E.space.pt) = E.space.pt) (i : ℤ) :
    Subsingleton (E.reducedCohomology R A i) := by
  have h : ∀ n : ℕ, Subsingleton (relativeCohomology R E.space.right A {E.space.pt} n) :=
    fun n => relativeCohomology.subsingleton_of_homotopy R A n K h0
      (fun t x hx => by
        rw [Set.mem_singleton_iff] at hx ⊢
        rw [hx]
        exact hpt t)
      fun x => h1 x
  exact inferInstanceAs (Subsingleton (∀ k : {k : ℕ // (k : ℤ) + E.degree = i},
    relativeCohomology R E.space.right A {E.space.pt} k))

end FormalSuspension

end Topology
