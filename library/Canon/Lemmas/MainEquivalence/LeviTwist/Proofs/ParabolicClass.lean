import Canon.ClassicalLanglands.WeilPairing.Proofs
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelInduction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepClass
import Canon.Lemmas.MainEquivalence.LeviTwist.Induction

/-!
# Determinants on the bundles of a parabolic subgroup

Every representation of a parabolic subgroup is a successive extension of representations of its
Levi subgroup.  So the determinant class of a representation of a parabolic subgroup is the pullback
of that of its restriction to the Levi subgroup.

## Main results

* `MainEquivalence.LeviTwist.repClass_eq_inducedPullback`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands AlgebraicGeometry.DetCohomology
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (ι : A →ₐc[k] B) (r : B →ₐc[k] A)

/-- A representation on which the group acts through an endomorphism of the group. -/
theorem nonempty_iso_restrict {U : FDComod.{u, u} k A}
    (hU : ∀ u : U, (r.comp ι).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u) :
    Nonempty (U ≅ (U.restrict ι.toCoalgHom).restrict r.toCoalgHom) := by
  rw [FDComod.restrict_restrict]
  exact ⟨FDComod.isoOfBijective (FDComod.ofHom (M := U)
    (N := U.restrict (r.toCoalgHom.comp ι.toCoalgHom)) LinearMap.id (LinearMap.ext fun u =>
      (hU u).trans (LinearMap.congr_fun (LinearMap.rTensor_id _ _) _).symm)) Function.bijective_id⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k B]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- If every representation of a group `P` has a non-zero subrepresentation that comes from a
quotient `M` of `P`, then determinant classes of representations of `P` are pulled back from `M`. -/
theorem repClass_eq_inducedPullback (h : ∀ V : FDComod.{u, u} k A, Nontrivial V →
      ∃ (U : FDComod.{u, u} k A) (i : U ⟶ V), Function.Injective (FDComod.Hom.toLinearMap i) ∧
        Nontrivial U ∧
        ∀ u : U, (r.comp ι).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u)
    {L : C.left.Modules} (hL : L.IsVectorBundle) (V : FDComod.{u, u} k A) :
    Bun.repClass C hL V = inducedPullback r C (Bun.repClass C hL (V.restrict ι.toCoalgHom)) := by
  obtain ⟨-, -, ⟨μ, hμ⟩, -⟩ := detCohomology_weilPairing_proved C.hom
  refine FDComod.eq_of_exists_subobject
    (fun U => ∀ u : U, (r.comp ι).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u)
    (Bun.repClass C hL)
    (fun V => inducedPullback r C (Bun.repClass C hL (V.restrict ι.toCoalgHom)))
    (Bun.repClass_eq_mul hL hμ) (fun S hS => ?_) (fun U hU => ?_) (fun W hW w => ?_) h V
  · exact (congrArg (inducedPullback r C) (Bun.repClass_eq_mul hL hμ _
      (FDComod.shortExact_map_restrict ι.toCoalgHom hS))).trans (map_mul _ _ _)
  · obtain ⟨e⟩ := nonempty_iso_restrict ι r hU
    exact (Bun.repClass_congr hL e).trans (inducedPullback_repClass r _ hL).symm
  · rw [Subsingleton.elim w 0]
    simp

end MainEquivalence.LeviTwist
