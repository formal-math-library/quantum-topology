import Canon.Lemmas.SingularHomology.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Ranks of singular homology and of singular chains

Rank computations for Mathlib's singular homology with coefficients in a module `A` that is free
of rank one over a nontrivial commutative ring `R`: the rank of `H_0(X; A)` is the number of path
components of `X`, and a space with infinitely many independent retractions onto a space carrying
a non-torsion class has homology of infinite rank.  The statements are about Mathlib's functors
themselves.
-/

universe w v t

open CategoryTheory Simplicial

namespace AlgebraicTopology

section Finsupp

variable {R : Type v} [CommRing R] [Nontrivial R]

/-- The free module on a type `ι` with coefficients in a module isomorphic to `R` has rank the
cardinality of `ι`, read as `0` when `ι` is infinite. -/
theorem finrank_finsupp_of_linearEquiv {A : Type t} [AddCommGroup A] [Module R A]
    (e : A ≃ₗ[R] R) (ι : Type w) : Module.finrank R (ι →₀ A) = Nat.card ι := by
  rw [(Finsupp.mapRange.linearEquiv (α := ι) e).finrank_eq, Module.finrank, rank_finsupp_self,
    Cardinal.toNat_lift]
  rfl

end Finsupp

section Zero

/-- In a totally disconnected space every path component is a point. -/
noncomputable def zerothHomotopyEquivOfTotallyDisconnected (X : Type w) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : X ≃ ZerothHomotopy X :=
  Equiv.ofBijective ZerothHomotopy.mk
    ⟨fun x y h => by
      have hy : y ∈ connectedComponent x :=
        pathComponent_subset_component x (Quotient.exact h)
      rw [connectedComponent_eq_singleton] at hy
      exact hy.symm, ZerothHomotopy.mk_surjective⟩

variable {R : Type v} [CommRing R] [Nontrivial R]

/-- The rank of `H_0(X; A)`, for `A` free of rank one, is the number of path components of `X`,
read as `0` when there are infinitely many. -/
theorem finrank_singularHomology_zero {A : ModuleCat.{max w t} R} (e : A ≃ₗ[R] R) (X : Type w)
    [TopologicalSpace X] :
    Module.finrank R (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj
      (TopCat.of X)) = Nat.card (ZerothHomotopy X) := by
  rw [(singularHomologyZeroLinearEquiv A X).finrank_eq]
  exact finrank_finsupp_of_linearEquiv e _

end Zero

section Sections

variable {R : Type v} [CommRing R] (A : ModuleCat.{max w t} R) {X Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A constant map induces the zero map on singular homology in positive degrees. -/
theorem singularHomologyFunctor_map_eq_zero_of_const {n : ℕ} (hn : n ≠ 0) (f : C(X, Y))
    (hf : ∃ y₀, ∀ x, f x = y₀)
    (c : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).map (TopCat.ofHom f)).hom c =
      0 := by
  obtain ⟨y₀, hy₀⟩ := hf
  have hfac : TopCat.ofHom f = TopCat.ofHom (ContinuousMap.const X PUnit.unit.{w + 1}) ≫
      TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} y₀) := by
    ext x
    exact hy₀ x
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace A hn PUnit.{w + 1}
  rw [hfac, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    Subsingleton.elim ((((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).map
      (TopCat.ofHom (ContinuousMap.const X PUnit.unit.{w + 1}))).hom c) 0, map_zero]

/-- If a space `X` has infinitely many independent retractions onto a space `Y` - maps
`s i : Y → X` and `p i : X → Y` with `p i ∘ s i = id` and `p j ∘ s i` constant for `i ≠ j` - and
`H_n(Y; A)`, `n ≠ 0`, has an element `c` that is not torsion, then `H_n(X; A)` has infinite
rank: the images of `c` under the maps `s i` are linearly independent. -/
theorem aleph0_le_rank_singularHomology_of_sections [Nontrivial R] {ι : Type*} [Infinite ι]
    {n : ℕ} (hn : n ≠ 0) (s : ι → C(Y, X)) (p : ι → C(X, Y)) (hps : ∀ i y, p i (s i y) = y)
    (hconst : ∀ i j, i ≠ j → ∃ y₀, ∀ y, p j (s i y) = y₀)
    (c : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of Y))
    (hc : ∀ r : R, r • c = 0 → r = 0) :
    Cardinal.aleph0 ≤ Module.rank R
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) := by
  have hli : LinearIndependent R fun i =>
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).map (TopCat.ofHom (s i))).hom
        c := by
    rw [linearIndependent_iff']
    intro F g hg j hj
    apply hc
    have h := congrArg
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).map (TopCat.ofHom (p j))).hom hg
    rw [map_sum, map_zero, Finset.sum_eq_single j] at h
    · rw [map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
        ← TopCat.ofHom_comp] at h
      have hid : (p j).comp (s j) = ContinuousMap.id Y := ContinuousMap.ext (hps j)
      rw [hid] at h
      simpa using h
    · intro i _ hij
      rw [map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
        ← TopCat.ofHom_comp, singularHomologyFunctor_map_eq_zero_of_const A hn _
          (hconst i j hij), smul_zero]
    · intro hj'
      exact absurd hj hj'
  have h := (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk ι)).trans hli.cardinal_lift_le_rank
  rwa [Cardinal.aleph0_le_lift] at h

end Sections

end AlgebraicTopology
