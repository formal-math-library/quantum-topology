import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Immersions
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ProductCrystals

/-!
# Immersed affine schemes of parameters

An affine scheme that is immersed in a scheme `Q` is locally closed, so a crystal on a product with
`Q` may be zero off it.

## Main results

* `SatakeTheory.MainEquivalence.exists_cutOut_immersedPoint`: the equations of an immersed scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.ClosedSupport (pointRange)
open LanglandsTheory.Kashiwara (CutOut cutOut_pointRange)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Q : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k}

/-- **An immersed affine scheme is cut out** in its ambient scheme by a closed and an open
condition. -/
theorem exists_cutOut_immersedPoint [IsSeparated Q.hom] [LocallyOfFiniteType Q.hom]
    [QuasiCompact Q.hom] (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj A)
    [IsImmersion v.left] :
    ∃ S O S' O' : Set (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Q)).obj,
      CutOut _ S O ∧ CutOut _ S' O' ∧ ∀ b, _root_.IsReduced ((ofFunctor _).p.obj b) →
        (b ∈ S ∩ O' ↔ ∃ a, Nonempty ((ofFunctorMap (coyonedaEquiv.symm v)).obj a ⟶ b)) := by
  obtain ⟨U, Z, hU, hZ, h⟩ := v.left.isLocallyClosed_range
  have hs := cutOut_pointRange Q.hom hZ.isOpen_compl
  rw [compl_compl] at hs
  refine ⟨_, _, _, _, hs, cutOut_pointRange Q.hom hU, fun b hb => ⟨fun hb' => ?_, ?_⟩⟩
  · have : AlgebraicGeometry.IsReduced (unop ((algSpec (CommRingCat.of k)).rightOp.obj b.1)).left :=
      have : _root_.IsReduced b.1 := hb
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of b.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset v b.2 (h ▸ Set.subset_inter hb'.2 hb'.1)
    obtain ⟨φ, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).full.map_surjective t
    exact ⟨⟨b.1, φ.unop⟩, ⟨eqToHom (Sigma.ext rfl (heq_of_eq ht))⟩⟩
  · rintro ⟨a, ⟨f⟩⟩
    have hr : pointRange b ⊆ Set.range v.left := by
      refine (ClosedSupport.pointRange_subset f).trans ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨((algSpec (CommRingCat.of k)).map a.2.op).left y, rfl⟩
    rw [h] at hr
    exact ⟨hr.trans Set.inter_subset_right, hr.trans Set.inter_subset_left⟩

end SatakeTheory.MainEquivalence
