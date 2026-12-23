import Canon.Lemmas.MainEquivalence.HighestParts.DualBorels
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.SatakeBorels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviSatake
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# The Satake functor of the centraliser of a cocharacter

Let `M` be the centraliser of a dominant cocharacter `μ` of a reductive group `G`.  Its dual group
is the Levi subgroup of a parabolic subgroup of the dual group of `G`.  For every Satake functor of
`G` there is one of `M` with the same values up to shifts, for the parabolic subgroup of `-μ`.

## Main result

* `MainEquivalence.exists_isLeviSatake`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands hiding schemePrestack

namespace MainEquivalence

variable {k H Λ Hd A B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The Satake functor of the centraliser of a dominant cocharacter `μ`** that belongs to one of
the whole group, for a Borel subgroup for which `-μ` is dominant. -/
theorem exists_isLeviSatake (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG BM : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {l : Module.Dual ℤ Λ →+ ℤ}
    {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum Pd.torus l π ι ρ ζ) {ηM : classifyingPoints k B ⟶ BM.obj}
    (hηM : IsClassifyingStack k B ηM) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {Pd' : Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
    (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
    -- the other Borel subgroup
    {I Y : Type u} [Finite I] [AddCommGroup Y] {D : RootDatum I Λ Y} [D.IsReduced]
    (R : RootDecomposition P.torus D) {b : D.Base} (hb₀ : ∀ j ∈ b.support, μ (D.root j) ≤ 0)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ =
      leviBorelTorus hG P.toBorelTorus μ) :
    ∃ (Qd : Pinning k Hd (Module.Dual ℤ Λ)) (S' : representationFamily X BM ⟶
        (automorphicFamily k (H ⧸ fixedIdeal (innerAction P.torus) μ) X : SSet.{u + 1})),
      Qd.torus = Pd.torus ∧ (R.toPinning P.isMaximalTorus b).IsDual Qd ∧
        IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S' ∧
        IsLeviSatake (R.toPinning P.isMaximalTorus b) (leviPinning hG P hμ) (-μ)
          (Bialgebra.Quotient.mkBialgHom (R := k) _) Qd Pd' η ηM θ S S' := by
  have := hD.finiteType
  have := hD.connectedSpace
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) μ) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨Qd, hQt, hQ⟩ := exists_isDual_toPinning hG hGd hdual R b
  have hπ : Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction P.torus) μ)) := Ideal.Quotient.mk_surjective
  have hP : (leviPinning hG P hμ).torus.comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction P.torus) μ)) = P.torus := DFunLike.ext _ _ fun _ => rfl
  have hμ' : (R.toPinning P.isMaximalTorus b).IsDominant (-μ) :=
    (R.toPinning P.isMaximalTorus b).toBorelTorus.isDominant_of_forall_simpleRoots hG fun β hβ => by
      obtain ⟨j, hj, rfl⟩ := (R.hasBasedRootDatum_toPinning P.isMaximalTorus b).image_support.ge hβ
      exact neg_nonneg.2 (hb₀ j hj)
  have hpos : (leviPinning hG P hμ).positiveRoots =
      {α ∈ (R.toPinning P.isMaximalTorus b).positiveRoots | (-μ) α = 0} := by
    have h := positiveRoots_leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ
    rw [hb] at h
    exact h.trans (Set.ext fun α => and_congr_right fun _ => neg_eq_zero.symm)
  have hker : RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ)) =
        fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ) :=
    Ideal.mk_ker.trans (show fixedIdeal (innerAction P.torus) (-μ) =
      fixedIdeal (innerAction P.torus) μ by simp [fixedIdeal]).symm
  obtain ⟨S', hS', h⟩ := exists_leviSatake hG (isReductive_levi hG P.toBorelTorus μ) hμ' hπ hker hP
    hpos hGd (hD.isReductive hGd) hQ hdual' hD.surjective_comp (hPd'.trans hQt.symm) hη hηM hθ hθω
    (isSatakeMap_of_isDual hG hGd hdual hQ rfl hQt hS)
  exact ⟨Qd, S', hQt, hQ, hS', h⟩

end MainEquivalence

end
