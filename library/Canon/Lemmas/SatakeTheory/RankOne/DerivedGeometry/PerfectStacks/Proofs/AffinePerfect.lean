import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeArtin
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Products

/-!
# Affine prestacks are perfect Artin stacks

The animated algebras have pushouts, so the map of an affine prestack to the point and its
diagonal are affine; being a derived stack covered by itself, it is a quasi-compact scheme with
affine diagonal, hence a perfect Artin stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main results

* `DerivedGeometry.Prestack.hasAffineDiagonal_spec`
* `DerivedGeometry.Prestack.isQuasiCompactScheme_spec`
* `DerivedGeometry.Prestack.isPerfectArtinStack_spec`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Affine prestacks have affine diagonal.** -/
theorem hasAffineDiagonal_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    HasAffineDiagonal (Spec A).proj := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have hpush := hasPushouts_animatedAlgebras hT
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  refine (hasAffineDiagonal_iff (Spec A).property).2 (isAffineMorphism_diagonal_of_affine hpush hid
    (Spec A).property (isAffineMorphism_of_isStronglyInitial hpush _ hid ?_
      ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩
      ⟨_, isStronglyInitial_ofAlgebraFunctor_ground k⟩))
  rw [Category.comp_id]
  exact (Spec A).property

/-- **Affine prestacks are quasi-compact schemes.** -/
theorem isQuasiCompactScheme_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsQuasiCompactScheme (Spec A) := by
  refine ⟨isDerivedStack_spec (isEquivalence_toAnimated k) A, 1, fun _ => Set.univ, fun _ =>
    ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩,
    fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨Spec.identityPoint A, fun _ => trivial⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := AffineOpenPoints.isStronglyInitial_identityPoint A n
    (σ ≫ (InfinityCat.fullSubcomplex (Spec A).points Set.univ).ι) (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- **Affine prestacks are perfect Artin stacks.** -/
theorem isPerfectArtinStack_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsPerfectArtinStack (Spec A) :=
  isPerfectArtinStack_of_isQuasiCompactScheme (isQuasiCompactScheme_spec A)
    (hasAffineDiagonal_spec A)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
