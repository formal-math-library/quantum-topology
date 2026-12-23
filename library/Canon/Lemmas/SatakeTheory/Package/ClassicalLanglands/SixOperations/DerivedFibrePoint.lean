import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DerivedFibre
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.PointDetection
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Rational points detect bounded holonomic complexes

Over an algebraically closed field a bounded complex `L` with holonomic cohomology is zero once,
at every rational point `p`, it is killed by the derived tensor product with a bimodule whose
stalk is induced on the right from the functions at the point, as the transfer bimodule of `p`
is.  For that bimodule the hypothesis says that the derived inverse image of `L` along `p` is
zero.

## Main results

* `ClassicalLanglands.isZero_of_derivedTensor_at_points`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {k : Type u} [Field k]

/-- The stalk of the spectrum of a field is a field. -/
theorem isField_stalk_spec_field (z : Spec (CommRingCat.of k)) :
    IsField ((Spec (CommRingCat.of k)).presheaf.stalk z) := by
  refine isField_stalk_of_closure_mem_irreducibleComponents _ z ?_
  have : Subsingleton ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hu : closure ({z} : Set ↥(Spec (CommRingCat.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun w => Subsingleton.elim z w ▸ subset_closure rfl
  rw [hu, irreducibleComponents_eq_singleton]
  rfl

attribute [local instance] sectionsAlgebra

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]

/-- **Rational points detect bounded holonomic complexes.** -/
theorem isZero_of_derivedTensor_at_points
    (α : constRing X.left.toTopCat k ⟶ (differentialOperatorSheaf X).obj)
    (T : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      RelativeBimodule p.left.base
        (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj
        (differentialOperatorSheaf X).obj)
    (hT : ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left)
      {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
      (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (hz : p.left z ∈ V),
      letI := Module.compHom ((Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.presheaf.stalk z)
        (p.left.stalkMap z).hom
      ∃ ι : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.presheaf.stalk z →+ (T p).RightStalk z,
        (stalkFrame X hV c hz).IsInducedRight ι)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hL : DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X)) L)
    (h : ∀ p, IsZero ((RelativeBimodule.derivedTensor
      (S := differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
      α (T p)).obj L)) :
    IsZero L := by
  have := fun x : X.left => HasDerivedCategory.standard (ModuleCat.{u} (X.left.presheaf.stalk x))
  by_contra hL₀
  obtain ⟨x, hx, hfib⟩ := exists_closedPoint_not_isZero_derivedFibre hL hL₀
  let z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  obtain ⟨p, rfl⟩ : ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, p.left z = x :=
    ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx),
      pointOfClosedPoint_apply X.hom x hx z⟩
  let B : CommRingCat.{u} := (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.presheaf.stalk z
  have := HasDerivedCategory.standard (ModuleCat.{u} B)
  have : IsClosedImmersion p.left := isClosedImmersion_of_comp_eq_id X.hom _ (Over.w p)
  have hfld : IsField B := isField_stalk_spec_field z
  refine hfib B (p.left.stalkMap z) (p.left.stalkMap_surjective z) ?_ ?_
  · let := hfld.toField
    have := RingHom.ker_isMaximal_of_surjective (p.left.stalkMap z).hom
      (p.left.stalkMap_surjective z)
    exact IsLocalRing.eq_maximalIdeal this
  obtain ⟨V, hzV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (p.left z)
  obtain ⟨ι, hι⟩ := hT p z hV c hzV
  obtain ⟨e⟩ := (T p).nonempty_extendScalars_iso_stalkTensor (p.left.stalkMap z) hι
  obtain ⟨⟨-, b, hb⟩, -⟩ := hL
  exact (T p).isZero_derivedExtendScalars_stalk α (p.left.stalkMap z)
    (ρ := stalkCoeff X (p.left z)) e
    (fun N hN =>
      letI : Module.Projective (OperatorStalk X (p.left z)) N :=
        (IsProjective.iff_projective (R := OperatorStalk X (p.left z)) N).2 hN
      (stalkFrame X hV c hzV).isFlatLeft_of_projective (M := N))
    L b hb fun i => Functor.map_isZero _ (Functor.map_isZero _ (h p))

end SatakePackage.ClassicalLanglands
