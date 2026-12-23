import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresPush
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPushes

/-!
# Roots of bundles over a smooth affine scheme

Bundles with a square root of a line and a map to a smooth affine scheme are a smooth affine scheme
over the bundles with a root.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_rootOver_map`: universal bundles.
* `SatakeTheory.MainEquivalence.hasSmoothFibres_rootOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k}

/-- Roots over an affine scheme are a left fibration over roots. -/
theorem leftFibrations_rootOver : SSet.leftFibrations (pointsMap (rootOver L (S := S))) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique (rootOver L (S := S)).toFunctor
    (fun P Q f => ?_) fun φ _ g w h => ?_
  · obtain ⟨m, hm⟩ := exists_rootOver_map_eq L (P := P)
      (Q := rootPoint Q ((P.point.snd.2 ≫ P.point.iso.inv) ≫ BunPoint.Hom.map
        (SquareRootPoint.Hom.point f))) f (Category.comp_id _).symm
    have h : (rootOver L).toFunctor.IsHomLift ((rootOver L).map m) m := inferInstance
    exact ⟨_, m, (congrArg (fun g => (rootOver L).toFunctor.IsHomLift g m) hm).mp h⟩
  · obtain ⟨χ, hχ, hu⟩ := existsUnique_factor_image (rootOver L (S := S)) φ g w h
    exact ⟨χ, hχ.symm, fun χ' h' => hu χ' h'.symm⟩

/-- A root whose functions are the coproduct of those of another one and of those on `S` is
universal. -/
theorem existsUnique_rootOver_map {y Q : (squareRootGerbe L).obj} (m : y ⟶ Q)
    {s : S ⟶ (squareRootGerbe L).p.obj Q} (hs : ∀ {R : CommAlgCat.{u} k}
      (a : (squareRootGerbe L).p.obj y ⟶ R) (t : S ⟶ R),
        ∃! g, (squareRootGerbe L).p.map m ≫ g = a ∧ s ≫ g = t)
    (z : (squareRootGerbe (lineOver L S)).obj) (h : y ⟶ (rootOver L).obj z) :
    ∃! χ : rootPoint Q s ⟶ z, m ≫ (rootOver L).map χ = h := by
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := hs ((squareRootGerbe L).p.map h) (z.point.snd.2 ≫ z.point.iso.inv)
  obtain ⟨γ, ⟨hγ, hγ'⟩, hu'⟩ := (squareRootGerbe L).existsUnique_factor m h g hg
  obtain ⟨χ, hχ⟩ := exists_rootOver_map_eq L (P := rootPoint Q s) γ
    ((congrArg (· ≫ _) (Category.comp_id s)).trans ((congrArg (s ≫ ·) hγ).trans hg'))
  refine ⟨χ, (congrArg (m ≫ ·) hχ).trans hγ', fun χ' h' => rootOver_map_injective L ?_⟩
  refine (hu' _ ⟨?_, h'⟩).trans hχ.symm
  refine hu _ ⟨((squareRootGerbe L).p.map_comp _ _).symm.trans (congrArg _ h'), ?_⟩
  refine (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (s ≫ ·) ((FiberProductPoint.Hom.w χ'.point).trans (Category.id_comp _))).trans
    χ'.point.snd.2

/-- **Roots over a smooth affine scheme** have smooth fibres over roots. -/
theorem hasSmoothFibres_rootOver [Algebra.Smooth k S] :
    HasSmoothFibres (rootOver L (S := S)) := fun y => by
  let A := (squareRootGerbe L).p.obj y
  obtain ⟨R, f, s, hs, hf⟩ : ∃ (R : CommAlgCat.{u} k) (f : A ⟶ R) (s : S ⟶ R),
      (∀ {R'} (a : A ⟶ R') (t : S ⟶ R'), ∃! g, f ≫ g = a ∧ s ≫ g = t) ∧
        f.hom.toRingHom.Smooth :=
    ⟨_, (CommAlgCat.binaryCofan A S).inl, (CommAlgCat.binaryCofan A S).inr, fun a t =>
      ⟨_, (Limits.BinaryCofan.IsColimit.desc' (CommAlgCat.binaryCofanIsColimit A S) a t).2,
        fun g hg => Limits.BinaryCofan.IsColimit.hom_ext (CommAlgCat.binaryCofanIsColimit A S)
          (hg.1.trans (Limits.BinaryCofan.IsColimit.desc' _ a t).2.1.symm)
          (hg.2.trans (Limits.BinaryCofan.IsColimit.desc' _ a t).2.2.symm)⟩,
      (RingHom.smooth_algebraMap (R := A) (S := TensorProduct k A S)).2 inferInstance⟩
  obtain ⟨Q, m, hm⟩ := (squareRootGerbe L).exists_lift y f
  obtain rfl : (squareRootGerbe L).p.obj Q = R := IsHomLift.codomain_eq _ f m
  obtain rfl := IsHomLift.eq_of_isHomLift (squareRootGerbe L).p f m
  exact ⟨rootPoint Q s, m, hf, fun h => existsUnique_rootOver_map L m hs _ h⟩

end SatakeTheory.MainEquivalence
