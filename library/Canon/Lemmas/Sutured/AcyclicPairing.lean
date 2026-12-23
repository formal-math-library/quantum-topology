/-
Sutured Floer complexes with an acyclic pairing of the generators.
-/
import Canon.Sutured.Floer
import Canon.Lemmas.LinearAlgebra.AcyclicPairing

/-!
# Vanishing of sutured Floer homology by an acyclic pairing

If the generators are paired into sources `a` and targets `e a` with signed count `±1` from `a`
to `e a`, and the counts from sources to the targets of other sources admit no closed zigzag,
then the homology over the integers is zero once the differential squares to zero.

## Main results

* `HeegaardFloer.CoherentOrientation.subsingleton_signedHomology_of_acyclicPairing`
* `Sutured.SurfaceFloerData.subsingleton_homology_of_acyclicPairing`
* `HeegaardFloer.subsingleton_differentialHomology_of_acyclicPairing`: the same modulo two, for
  any matrix of counts.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HeegaardFloer

/-- A complex over the field with two elements given by a matrix of counts has no homology when
its basis has an acyclic pairing by odd counts. -/
theorem subsingleton_differentialHomology_of_acyclicPairing {G : Type*} [Finite G]
    (n : G → G → ZMod 2) {A : Set G} (e : ↥A ≃ ↥Aᶜ)
    (hd : ∀ c, Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (n x y))
      (Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (n x y)) c) = 0)
    (hunit : ∀ a : A, n a (e a) = 1)
    (hacyclic : ∀ a : A, ¬ Relation.TransGen
      (fun a a' : A => a ≠ a' ∧ n a (e a') ≠ 0) a a) :
    Subsingleton (differentialHomology
      (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (n x y))) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have happly : ∀ x y, Finsupp.linearCombination (ZMod 2)
      (fun x => ∑ᶠ y, Finsupp.single y (n x y)) (Finsupp.single x 1) y = n x y := fun x y => by
    simp [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Submodule.Quotient.subsingleton_iff.2
    (Finsupp.submoduleOf_range_ker_eq_top_of_acyclicPairing _ e hd (fun a => ?_) fun a => ?_)
  · rw [happly, hunit a]
    exact isUnit_one
  · simpa only [happly] using hacyclic a

end HeegaardFloer

namespace HeegaardFloer.CoherentOrientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
  (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) {G : Set ↥(Tα ∩ Tβ)} [Finite G]

/-- The coefficient of the differential from `x` to `y` is the signed count of disks. -/
theorem signedDifferential_single_apply (x y : G) :
    o.signedDifferential J P G (Finsupp.single x 1) y =
      o.signedCount J x y (P x y) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp [signedDifferential, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- The signed homology is zero when the generators have an acyclic pairing by counts `±1`. -/
theorem subsingleton_signedHomology_of_acyclicPairing {A : Set G} (e : ↥A ≃ ↥Aᶜ)
    (hd : ∀ c, o.signedDifferential J P G (o.signedDifferential J P G c) = 0)
    (hunit : ∀ a : A, IsUnit (o.signedCount J (a : G) (e a : G) (P (a : G) (e a : G))))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen (fun a a' : A => a ≠ a' ∧
      o.signedCount J (a : G) (e a' : G) (P (a : G) (e a' : G)) ≠ 0) a a) :
    Subsingleton (o.signedHomology J P G) := by
  refine Submodule.Quotient.subsingleton_iff.2
    (Finsupp.submoduleOf_range_ker_eq_top_of_acyclicPairing _ e hd (fun a => ?_) fun a => ?_)
  · rw [o.signedDifferential_single_apply]
    exact hunit a
  · simpa only [o.signedDifferential_single_apply] using hacyclic a

end HeegaardFloer.CoherentOrientation

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- Sutured Floer homology of a diagram is zero when the generators in `G` have an acyclic
pairing by counts `±1` and the differential squares to zero. -/
theorem subsingleton_homology_of_acyclicPairing (J : T.Path) (or : T.Orientations)
    {G : Set D.Generator} [Finite G] {A : Set G} (e : ↥A ≃ ↥Aᶜ)
    (hd : ∀ c, or.signedDifferential J.1 D.IsCounted G
      (or.signedDifferential J.1 D.IsCounted G c) = 0)
    (hunit : ∀ a : A, IsUnit
      (or.signedCount J.1 (a : G) (e a : G) (D.IsCounted (a : G) (e a : G))))
    (hacyclic : ∀ a : A, ¬ Relation.TransGen (fun a a' : A => a ≠ a' ∧
      or.signedCount J.1 (a : G) (e a' : G) (D.IsCounted (a : G) (e a' : G)) ≠ 0) a a) :
    Subsingleton (T.homology J or G) :=
  or.subsingleton_signedHomology_of_acyclicPairing J.1 D.IsCounted e hd hunit hacyclic

end Sutured.SurfaceFloerData
