/-
The pinned group recognised from highest weights and vectors in the simple root spaces.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.SatakeCategory.DualGroup.DualPinning
import Canon.Lemmas.SatakeCategory.DualGroup.Recognition

/-!
# The pinned Tannakian group

The parts of the recognition put together: a Hopf algebra with semisimple comodules whose
simple ones have highest weights as for a based root datum `(R', b')`, with a non-zero vector in
the weight space of each simple root, is that of a connected reductive group pinned by these
vectors with based root datum `(R', b')`. For the Satake category this is the dual group with
the pinning given by the hard Lefschetz derivation.

## Main results

* `SatakeCategory.exists_pinnedGroup_of_highestWeights`: the pinned group.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing Set

universe u w

namespace SatakeCategory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι' : Type w} [Finite ι'] {Y' : Type u} [AddCommGroup Y'] {R' : RootDatum ι' X Y'}
  [R'.IsReduced] (b' : R'.Base) {L : X → FDComod k H}

/-- A semisimple category of comodules with the highest weights of a based root datum, and
vectors in its simple root spaces, gives a pinned connected reductive group with that datum. -/
theorem exists_pinnedGroup_of_highestWeights
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hsimple : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z →
      ∃ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) ∧ Nonempty (Z ≅ L μ))
    (hzero : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1})
    (hadd : ∀ μ ν, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) →
      (∀ i : b'.support, 0 ≤ R'.coroot' i ν) →
      ∃ f : L (μ + ν) ⟶ FDComod.tensorObj (L μ) (L ν),
        Function.Injective (FDComod.Hom.toLinearMap f))
    (htop : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i : b'.support, 0 ≤ R'.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ AddSubmonoid.closure (R'.root '' b'.support))
    (e : b'.support → PointDerivation k H) (he0 : ∀ i, e i ≠ 0)
    (he : ∀ i l, ⁅torusLie φ l, e i⁆ = l (R'.root i) • e i) :
    Algebra.FiniteType k H ∧ ConnectedSpace (PrimeSpectrum H) ∧ IsReductive k H ∧
      ∃ Q : Pinning k H X, Q.torus = φ ∧ Q.HasBasedRootDatum R' b' ∧
        ∀ i : b'.support, Q.rootVector (R'.root i) = e i := by
  have := Fintype.ofFinite ι'
  have hft : Algebra.FiniteType k H := finiteType_of_highestWeights hss hall hzero hadd
  have hconn : ConnectedSpace (PrimeSpectrum H) :=
    connectedSpace_of_highestWeights φ hss hall hzero htop
  obtain ⟨hred, hsurj, hmax⟩ := isReductive_and_minimal_isTorus_of_highestWeights φ
    (α := fun i : b'.support => R'.root i) b'.linearIndepOn_root
    (b'.linearIndepOn_coroot.linearIndependent.map' R'.flip.toLinearMap
      (LinearMap.ker_eq_bot.2 R'.flip.toPerfPair.injective))
    hss hsimple hall htop (by rwa [image_eq_range] at hle)
  obtain ⟨ι, _, R, -, hR, ⟨F⟩⟩ := hred.exists_rootDecomposition hsurj
    fun ξ hξ => IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero hsurj hmax hred hξ
  have := Fintype.ofFinite ι
  exact ⟨hft, hconn, hred,
    exists_pinning_hasBasedRootDatum b' F hmax htop hle hsimple hall e he0 he⟩

end SatakeCategory
