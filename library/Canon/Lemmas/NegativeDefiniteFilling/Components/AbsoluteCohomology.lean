/-
Absolute cohomology of a space split into finitely many open and closed pieces.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Components.Cohomology
import Canon.Lemmas.RelativeCohomology.ForgetEmpty

/-!
# Absolute classes of finitely many open and closed pieces

The cohomology classes of a space that is the union of finitely many disjoint open pieces are the
families of classes of the pieces.

## Main results

* `FloerAnalysis.bijective_pieces_of_eq`: relative to a set with given traces on the pieces.
* `FloerAnalysis.bijective_pieces_singularCohomologyB`: absolute classes.
-/

open Set TopologicalSpace AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
  {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι] {U : ι → Opens X}
  (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)

include hd hc in
/-- Restriction to the pieces is bijective, relative to any sets equal to the traces of `T`. -/
theorem bijective_pieces_of_eq (T : Set X) (m : ℕ) {S : ∀ i, Set (U i)}
    (hS : ∀ i, S i = Subtype.val ⁻¹' T) (hm : ∀ i, MapsTo (opensInclusion (U i)) (S i) T) :
    Function.Bijective (LinearMap.pi fun i =>
      relativeCohomology.map R A (m + 1) (opensInclusion (U i)) (hm i) :
        relativeCohomology R X A T (m + 1) →ₗ[R]
          ∀ i, relativeCohomology R (U i) A (S i) (m + 1)) := by
  obtain rfl : S = fun i => Subtype.val ⁻¹' T := funext hS
  exact bijective_piecesRestrict hd hc T m

include hd hc in
/-- The absolute classes of a space are the families of those of its pieces. -/
theorem bijective_pieces_singularCohomologyB (m : ℕ) :
    Function.Bijective (LinearMap.pi fun i =>
      singularCohomologyB.map R A (m + 1) (opensInclusion (U i)) :
        singularCohomologyB R X A (m + 1) →ₗ[R] ∀ i, singularCohomologyB R (U i) A (m + 1)) := by
  have h := bijective_piecesRestrict (R := R) (A := A) hd hc ∅ m
  have he : ∀ i, Function.Bijective
      (relativeCohomology.forget R (U i) A (Subtype.val ⁻¹' (∅ : Set X)) (m + 1)) := fun i =>
    relativeCohomology.forget_empty_bijective R A preimage_empty _
  have hX := relativeCohomology.forget_empty_bijective R A (rfl : (∅ : Set X) = ∅) (m + 1)
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := hX.2 a
    obtain ⟨b, rfl⟩ := hX.2 b
    refine congrArg _ (h.1 (funext fun i => (he i).1 ?_))
    rw [piecesRestrict_apply, piecesRestrict_apply, forget_map_opensInclusion,
      forget_map_opensInclusion]
    exact congrFun hab i
  · choose a' ha' using fun i => (he i).2 (a i)
    obtain ⟨c, rfl⟩ := h.2 a'
    exact ⟨relativeCohomology.forget R X A ∅ (m + 1) c,
      funext fun i => (forget_map_opensInclusion c i).symm.trans (ha' i)⟩

end FloerAnalysis

end
