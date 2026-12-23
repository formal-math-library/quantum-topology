import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.RhoDegree

/-!
# The degree `2ρ` as a sum over a based root datum

For a based root datum of a pinned group the sum `2ρ` of the positive roots is the sum of the
positive roots of the base, so that the value of a character of the dual torus at `2ρ` is its value
at the sum of the positive coroots of the dual datum.

## Main results

* `SatakeTheory.twoRho_eq_of_hasBasedRootDatum`
* `SatakeTheory.evalDegree_twoRho_eq_twoRhoCheckMap`
* `SatakeTheory.exists_dualBasedRootDatum_evalDegree_eq`
-/

noncomputable section

open HopfAlgebra RootPairing Set Module

universe u

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {ι : Type u} [Fintype ι] {R : RootDatum ι X (Module.Dual ℤ X)} {b : R.Base}

include hG in
/-- `2ρ` is the sum of the positive roots of a base for the Borel subgroup. -/
theorem twoRho_eq_of_hasBasedRootDatum (hR : P.HasBasedRootDatum R b) :
    P.twoRho = b.twoRho := by
  classical
  have := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hG hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  have : R.IsReduced := (SatakeCategory.exists_rootDecomposition_pinning hG hR).1
  obtain ⟨b', hb', hR'⟩ := F.exists_hasBasedRootDatum (P := P.toBorelTorus)
  have hs : b'.support = b.support := Finset.coe_injective
    (R.root.injective.image_injective (hR'.image_support.trans hR.image_support.symm))
  obtain rfl : b' = b := by
    cases b; cases b'; cases hs; rfl
  rw [BorelTorus.twoRho, F.positiveRoots_eq hb', finsum_mem_image R.root.injective.injOn,
    finsum_mem_eq_toFinset_sum, Base.twoRho]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

include hG in
/-- The value at `2ρ` is the value at the sum of the positive coroots of the dual datum. -/
theorem evalDegree_twoRho_eq_twoRhoCheckMap (hev : ∀ x l, R.toLinearMap x l = l x)
    (hR : P.HasBasedRootDatum R b) :
    evalDegree k P.twoRho = twoRhoCheckMap k b.flip := by
  rw [twoRho_eq_of_hasBasedRootDatum hG hR]
  exact AddMonoidHom.ext fun l => congrArg Int.cast (hev b.twoRho l).symm

omit [Fintype ι] in
include hG in
/-- **A dual pinning has a based root datum in which the degree is the value at `2ρ`.** -/
theorem exists_dualBasedRootDatum_evalDegree_eq {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {Pd : Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd) :
    ∃ (ι' : Type u) (_ : Fintype ι') (R' : RootDatum ι' (Module.Dual ℤ X) X) (b' : R'.Base),
      Pd.HasBasedRootDatum R' b' ∧ evalDegree k P.twoRho = twoRhoCheckMap k b' := by
  obtain ⟨ι', _, R', b', hev, hR', hRd⟩ := hdual
  have := Fintype.ofFinite ι'
  exact ⟨ι', inferInstance, R'.flip, b'.flip, hRd, evalDegree_twoRho_eq_twoRhoCheckMap hG hev hR'⟩

end SatakePackage.SatakeTheory

end
