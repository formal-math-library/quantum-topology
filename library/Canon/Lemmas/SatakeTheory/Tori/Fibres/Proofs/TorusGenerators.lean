import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.KernelGenerators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TuplesPresentable
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.LocalSystems

/-!
# Generators of the half-twisted crystals on bundles of a torus with a tuple of points

The kernel of a torus has an invertible transform to the crystals on its stack of bundles, so
exterior products generate the crystals on the product of this stack with any prestack, and those of
half-twisted crystals generate the half-twisted crystals on bundles with a tuple of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.generatesUnderColimits_bunStack`: crystals on bundles times a prestack.
* `SatakeTheory.Tori.generatesUnderColimits_pointsStack`: half-twisted crystals with tuples of points.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard
  LanglandsStatement LanglandsStatement.RankOne LanglandsSpectral
  InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Exterior products generate** the crystals on the bundles of a torus times any prestack. -/
theorem generatesUnderColimits_bunStack {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {T : ClassicalPrestack k} {hT₀ : Quasicategory (QCoh T.deRham : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T.deRham : SSet.{u + 1})) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (exteriorCrystals (bunStack X (hopfGroup k H)) T) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Z, ζ, M, a, m, Q, hζ, -, -, hm, hQ, hW₁, h⟩ := exists_rankOneKernel hq X
  obtain ⟨BG, η, -, hη, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k (Fin r → ℤ))
    (isEquivalence_toAnimated k)
  let ed := BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ))
  choose f hf using fun j => exists_inducedMap hη hζ (coordinate ed j)
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (torusClass X f (coordinate e) (sheafClass Q))
  obtain ⟨-, w, -⟩ := exists_trivialLocalSystem X η
  exact generatesUnderColimits_deRham_prod (IsTransformKernel.generatesUnderColimits
    (isPerfectArtinStack_localSystems X hη ed) w (isLineBundle_of_pairClass _ _ hQ.1 hK)
      (isTransformKernel_torus hq hζ hW₁ hQ.1 h r hη ed e hf hK) hT)

/-- **Exterior products generate** the half-twisted crystals on the bundles of a torus with a tuple
of points. -/
theorem generatesUnderColimits_pointsStack {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (hT : Function.Injective P.torus)
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L) (ι : Type u) [Finite ι] :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (twistedExteriorCrystals L (pointsStack X ι)) := by
  have := isCocomm_of_injective hT
  obtain ⟨t⟩ := nonempty_iso_trivial_of_isDetLine hL
  obtain ⟨_, hι⟩ := exists_isPresentable_qcoh_deRham_pointsStack X ι
  exact generatesUnderColimits_halfTwistedProd _ t
    (generatesUnderColimits_bunStack (torusCoordinates hT (Module.finBasis ℤ Λ)) hι)

end SatakeTheory.Tori
